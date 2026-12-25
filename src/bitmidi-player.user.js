// ==UserScript==
// @name         BitMidi Player
// @namespace    https://github.com/VashSan/userscripts
// @version      1.0.0
// @description  Replaces the player on bitmidi.com: pause, seeking, volume, piano and spectrum view, metadata
// @author       VashSan
// @homepageURL  https://github.com/VashSan/userscripts
// @supportURL   https://github.com/VashSan/userscripts/issues
// @downloadURL  https://raw.githubusercontent.com/VashSan/userscripts/main/src/bitmidi-player.user.js
// @updateURL    https://raw.githubusercontent.com/VashSan/userscripts/main/src/bitmidi-player.user.js
// @match        https://bitmidi.com/*
// @exclude      https://bitmidi.com/embed/*
// @grant        none
// @inject-into  page
// @run-at       document-idle
// @noframes
// ==/UserScript==

// Copyright (c) 2026 VashSan

/*
 * Uses the synth (libtimidity as WebAssembly) and the instruments that BitMidi
 * itself serves under /timidity/. Nothing is loaded from third-party servers.
 *
 * Keys: Space pause · ←/→ seek 5 s · M mute · V view · I metadata · F fullscreen
 * Mouse:  click on the view = pause, drag or mouse wheel = seek
 */
(() => {
  'use strict';

  // ───────────────────────── Configuration ─────────────────────────

  const CONFIG = {
    synthUrl: '/timidity/',
    windowSeconds: 3,     // how far the piano view looks ahead
    seekStep: 5,          // arrow keys, in seconds
    wheelStep: 1.5,       // mouse wheel per notch, in seconds
    maxParticles: 500,
  };

  const SAMPLE_RATE = 44100;
  const CHUNK_FRAMES = 8192;
  const FORMAT_S16 = 0x8010;
  const LOOKAHEAD = 3;    // seconds of audio in advance; bridges throttled timers in background tabs
  const DRUM_CHANNEL = 9;

  const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)');
  const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));

  const settings = {
    volume: 0.8, view: 'piano', endMode: 'stop', collapsed: false, info: false,
    ...(() => {
      try { return JSON.parse(localStorage.getItem('bitmidi-player')) ?? {}; } catch { return {}; }
    })(),
  };
  const saveSettings = () => {
    try { localStorage.setItem('bitmidi-player', JSON.stringify(settings)); } catch { /* ignore */ }
  };

  // ───────────────────────── MIDI-Parser ─────────────────────────
  // For display only. libtimidity generates the sound from the same bytes.

  /** MIDI defines no character encoding: try UTF-8, then Shift-JIS, else Windows-1252. */
  function decodeText(bytes) {
    const attempt = encoding => {
      try { return new TextDecoder(encoding, { fatal: true }).decode(bytes); } catch { return null; }
    };
    const utf8 = attempt('utf-8');
    if (utf8 !== null) return utf8;
    const japanese = attempt('shift_jis');
    if (japanese && /[\u3040-\u30fa]/.test(japanese)) return japanese;
    return new TextDecoder('windows-1252').decode(bytes);
  }

  function parseMidi(bytes) {
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const tag = p => String.fromCharCode(bytes[p], bytes[p + 1], bytes[p + 2], bytes[p + 3]);

    let p = 0;
    while (p < bytes.length - 14 && tag(p) !== 'MThd') p++;   // skips RIFF wrappers (.rmi)
    if (tag(p) !== 'MThd') throw new Error('No MIDI header');

    const format = view.getUint16(p + 8);
    const division = view.getInt16(p + 12);
    p += 8 + view.getUint32(p + 4);

    const raw = [];      // [tick, duration, pitch, velocity, channel]
    const tempos = [];   // [tick, µs per quarter note]
    const tracks = [];   // { name, channels: Map(channel → note count), texts: [[type, text]] }
    const programs = new Map();   // channel → Set(program number)
    let timeSignature = null;
    let keySignature = null;
    let trackOffset = 0;

    while (p + 8 <= bytes.length) {
      const isTrack = tag(p) === 'MTrk';
      const end = Math.min(bytes.length, p + 8 + view.getUint32(p + 4));
      p += 8;
      if (isTrack) {
        const lastTick = parseTrack(p, end, trackOffset);
        if (format === 2) trackOffset = lastTick;             // format 2: tracks one after another
      }
      p = end;
    }

    function parseTrack(pos, end, tick) {
      const open = new Map();
      const track = { name: '', channels: new Map(), texts: [] };
      tracks.push(track);
      let status = 0;
      let running = 0;
      const varlen = () => {
        let v = 0, b;
        do { b = bytes[pos++]; v = (v << 7) | (b & 0x7f); } while (b & 0x80 && pos < end);
        return v;
      };
      const close = key => {
        const note = open.get(key)?.shift();
        if (note) note[1] = tick - note[0];
      };

      while (pos < end) {
        tick += varlen();
        if (pos >= end) break;
        if (bytes[pos] & 0x80) {
          status = bytes[pos++];
          if (status < 0xf0) running = status;
        } else {
          status = running;                                   // also applies across meta events
          if (!status) { pos++; continue; }
        }

        if (status === 0xff) {
          const type = bytes[pos++];
          const len = varlen();
          if (type === 0x51 && len === 3) {
            tempos.push([tick, (bytes[pos] << 16) | (bytes[pos + 1] << 8) | bytes[pos + 2]]);
          } else if (type >= 0x01 && type <= 0x07) {
            const text = decodeText(bytes.subarray(pos, Math.min(end, pos + len)));
            if (type === 0x03) track.name ||= text.trim(); else track.texts.push([type, text]);
          } else if (type === 0x58 && len >= 2) {
            timeSignature ??= `${bytes[pos]}/${2 ** bytes[pos + 1]}`;
          } else if (type === 0x59 && len >= 2) {
            keySignature ??= { sharps: view.getInt8(pos), minor: bytes[pos + 1] === 1 };
          }
          pos += len;
          if (type === 0x2f) break;
        } else if (status === 0xf0 || status === 0xf7) {
          pos += varlen();
        } else {
          const cmd = status & 0xf0;
          const ch = status & 0x0f;
          const a = bytes[pos++];
          const b = cmd === 0xc0 || cmd === 0xd0 ? 0 : bytes[pos++];
          const key = (ch << 8) | a;
          if (cmd === 0xc0) {
            if (!programs.has(ch)) programs.set(ch, new Set());
            programs.get(ch).add(a);
          } else if (cmd === 0x90 && b > 0) {
            track.channels.set(ch, (track.channels.get(ch) ?? 0) + 1);
            const note = [tick, -1, a, b, ch];
            raw.push(note);
            if (!open.has(key)) open.set(key, []);
            open.get(key).push(note);
          } else if (cmd === 0x80 || cmd === 0x90) {
            close(key);
          }
        }
      }
      for (const list of open.values()) for (const n of list) n[1] = tick - n[0];
      return tick;
    }

    // ticks → seconds
    let toSeconds;
    if (division < 0) {
      const ticksPerSecond = -(division >> 8) * (division & 0xff);
      toSeconds = tick => tick / ticksPerSecond;
    } else {
      tempos.sort((x, y) => x[0] - y[0]);
      const map = [{ tick: 0, sec: 0, spt: 0.5 / division }];
      for (const [tick, us] of tempos) {
        const last = map[map.length - 1];
        map.push({ tick, sec: last.sec + (tick - last.tick) * last.spt, spt: us / 1e6 / division });
      }
      toSeconds = tick => {
        let lo = 0, hi = map.length - 1;
        while (lo < hi) {
          const mid = (lo + hi + 1) >> 1;
          if (map[mid].tick <= tick) lo = mid; else hi = mid - 1;
        }
        return map[lo].sec + (tick - map[lo].tick) * map[lo].spt;
      };
    }

    const notes = raw
      .map(([tick, dur, pitch, vel, ch]) => {
        const t = toSeconds(tick);
        return { t, d: Math.max(0.03, toSeconds(tick + Math.max(0, dur)) - t), pitch, vel: vel / 127, ch };
      })
      .sort((x, y) => x.t - y.t);

    // libtimidity cuts off silence before the first note, the display has to do so too.
    const lead = notes[0]?.t ?? 0;
    let maxDuration = 0;
    for (const n of notes) {
      n.t -= lead;
      if (n.ch !== DRUM_CHANNEL) maxDuration = Math.max(maxDuration, n.d);
    }
    const meta = {
      ...collectTexts(tracks),
      format, tracks, programs, timeSignature, keySignature,
      noteCount: notes.length,
      bpm: (tempos.length ? tempos : [[0, 500000]]).filter(([, us]) => us > 0).map(([, us]) => 60e6 / us),
    };
    return { notes, maxDuration, meta };
  }

  /** Sorts the text fields of all tracks: title, copyright, lyrics and other texts. */
  function collectTexts(tracks) {
    const all = tracks.flatMap(t => t.texts);
    const unique = list => [...new Set(list.map(t => t.trim()).filter(Boolean))];
    const ofType = (...types) => all.filter(([type]) => types.includes(type)).map(([, text]) => text);

    // karaoke files (.kar) store title and syllables in ordinary text fields
    const plain = ofType(0x01);
    const isKaraoke = plain.some(t => /^@[KTL]/.test(t));
    const karaokeTag = tag => unique(plain.filter(t => t.startsWith(tag)).map(t => t.slice(2)));

    const syllablesOf = track => track.texts
      .filter(([type, text]) => type === 0x05 || (isKaraoke && type === 0x01 && !text.startsWith('@')))
      .map(([, text]) => text);
    const syllables = tracks.map(syllablesOf).sort((a, b) => b.length - a.length)[0] ?? [];
    const lyrics = syllables.join('')
      .replace(/\r\n?/g, '\n').replace(/\\/g, '\n\n').replace(/\//g, '\n')
      .replace(/\n{3,}/g, '\n\n').trim();

    return {
      titles: isKaraoke ? karaokeTag('@T') : [],
      copyright: unique(ofType(0x02)),
      texts: unique([...(isKaraoke ? karaokeTag('@I') : plain), ...ofType(0x04, 0x07)]),
      markers: unique(ofType(0x06)),
      lyrics,
    };
  }

  /** Index of the first note with t >= time. */
  function firstNoteAt(notes, time) {
    let lo = 0, hi = notes.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (notes[mid].t < time) lo = mid + 1; else hi = mid;
    }
    return lo;
  }

  // ───────────────────────── Audio engine ─────────────────────────
  // Renders ahead in chunks and schedules them on the AudioContext clock.
  // Pause = suspend the context, seek = drop scheduled chunks and render anew.

  class Engine {
    onEnded = () => {};
    onProgress = () => {};
    duration = 0;
    playing = false;

    #lib = null;
    #libPromise = null;
    #song = 0;
    #pcm = 0;
    #loadId = 0;
    #sources = new Set();
    #bus = null;
    #base = 0;         // context time that corresponds to song position 0
    #nextTime = 0;     // context time of the next chunk
    #eof = false;
    #timer = 0;

    constructor(volume) {
      this.ctx = new AudioContext({ sampleRate: SAMPLE_RATE });
      this.gain = this.ctx.createGain();
      this.analyser = this.ctx.createAnalyser();
      this.analyser.fftSize = 4096;
      this.analyser.smoothingTimeConstant = 0.75;
      // analyser before the volume, so the display does not vanish at low volume
      this.analyser.connect(this.gain).connect(this.ctx.destination);
      this.volume = volume;
    }

    set volume(v) { this.gain.gain.setTargetAtTime(v * v, this.ctx.currentTime, 0.01); }

    get loaded() { return this.#song !== 0; }

    get position() {
      if (!this.#song) return 0;
      const t = this.ctx.currentTime - (this.ctx.outputLatency || 0) - this.#base;
      return clamp(t, 0, this.duration);
    }

    init() {
      this.#libPromise ??= this.#initLib().catch(err => { this.#libPromise = null; throw err; });
      return this.#libPromise;
    }

    async #initLib() {
      if (!window.LibTimidity) {
        await new Promise((resolve, reject) => {
          const s = document.createElement('script');
          s.src = CONFIG.synthUrl + 'libtimidity.js';
          s.onload = resolve;
          s.onerror = () => reject(new Error('Could not load libtimidity.js'));
          document.head.append(s);
        });
      }
      const [lib, cfg] = await Promise.all([
        window.LibTimidity({ locateFile: f => new URL(CONFIG.synthUrl + f, location.origin).href }),
        this.#fetchBytes(CONFIG.synthUrl + 'freepats.cfg'),
      ]);
      lib.FS.writeFile('/timidity.cfg', cfg);
      if (lib._mid_init('/timidity.cfg') !== 0) throw new Error('libtimidity failed to start');
      this.#pcm = lib._malloc(CHUNK_FRAMES * 4);
      this.#lib = lib;
    }

    async #fetchBytes(url) {
      const res = await fetch(url);
      if (!res.ok) throw new Error(`HTTP ${res.status}: ${url}`);
      return new Uint8Array(await res.arrayBuffer());
    }

    /** Loads a song. Returns false if another one has been requested in the meantime. */
    async load(bytes) {
      const id = ++this.#loadId;
      this.unload();
      await this.init();
      if (id !== this.#loadId) return false;

      let song = this.#open(bytes);
      const missing = this.#missingInstruments(song);
      if (missing.length) {
        let done = 0;
        this.onProgress(0, missing.length);
        // allSettled: if an instrument is missing, the rest still plays
        await Promise.allSettled(missing.map(async path => {
          const data = await this.#fetchBytes(CONFIG.synthUrl + path);
          this.#writeFile(path, data);
          if (id === this.#loadId) this.onProgress(++done, missing.length);
        }));
        this.#lib._mid_song_free(song);
        if (id !== this.#loadId) return false;
        song = this.#open(bytes);
      }

      this.#song = song;
      this.duration = this.#lib._mid_song_get_total_time(song) / 1000;
      this.seek(0);
      return true;
    }

    cancelLoad() { this.#loadId++; }

    #open(bytes) {
      const lib = this.#lib;
      const opts = lib._mid_alloc_options(SAMPLE_RATE, FORMAT_S16, 2, CHUNK_FRAMES);
      const mem = lib._malloc(bytes.length);
      lib.HEAPU8.set(bytes, mem);
      const stream = lib._mid_istream_open_mem(mem, bytes.length);
      const song = lib._mid_song_load(stream, opts);
      lib._mid_istream_close(stream);
      lib._free(opts);
      lib._free(mem);
      if (!song) throw new Error('File is not readable MIDI');
      return song;
    }

    #missingInstruments(song) {
      const count = this.#lib._mid_get_load_request_count(song);
      const paths = Array.from({ length: count }, (_, i) =>
        this.#lib.UTF8ToString(this.#lib._mid_get_load_request(song, i)));
      return [...new Set(paths)];
    }

    #writeFile(path, data) {
      let dir = '';
      for (const part of path.split('/').slice(0, -1)) {
        dir += '/' + part;
        try { this.#lib.FS.mkdir(dir); } catch { /* already exists */ }
      }
      this.#lib.FS.writeFile('/' + path, data);
    }

    unload() {
      this.pause();
      this.#dropScheduled();
      if (this.#song) this.#lib._mid_song_free(this.#song);
      this.#song = 0;
      this.duration = 0;
    }

    play() {
      if (!this.#song) return;
      if (this.#eof && this.position >= this.duration - 0.05) this.seek(0);
      this.playing = true;
      this.ctx.resume();
      this.#pump();
      clearInterval(this.#timer);
      this.#timer = setInterval(() => this.#pump(), 100);
    }

    pause() {
      this.playing = false;
      clearInterval(this.#timer);
      this.ctx.suspend();
    }

    seek(time) {
      if (!this.#song) return;
      time = clamp(time, 0, Math.max(0, this.duration - 0.05));
      this.#dropScheduled();
      this.#lib._mid_song_start(this.#song);      // otherwise libtimidity renders nothing after the song has ended
      this.#lib._mid_song_seek(this.#song, Math.floor(time * 1000));
      this.#eof = false;
      this.#nextTime = this.ctx.currentTime + 0.05;
      this.#base = this.#nextTime - time;
      if (this.playing) this.#pump();
    }

    #dropScheduled() {
      const bus = this.#bus;
      if (bus) {
        // fade out briefly instead of cutting hard, otherwise it clicks
        bus.gain.setTargetAtTime(0, this.ctx.currentTime, 0.008);
        for (const s of this.#sources) s.stop(this.ctx.currentTime + 0.05);
      }
      this.#sources.clear();
      this.#bus = this.ctx.createGain();
      this.#bus.connect(this.analyser);
    }

    #pump() {
      if (!this.playing || !this.#song) return;
      const now = this.ctx.currentTime;
      if (this.#eof) {
        if (now >= this.#nextTime) {
          this.pause();
          this.onEnded();
        }
        return;
      }
      if (this.#nextTime < now) {                 // main thread stalled too long: catch up the clock
        this.#base += now + 0.02 - this.#nextTime;
        this.#nextTime = now + 0.02;
      }
      const started = performance.now();
      const minLead = document.hidden ? LOOKAHEAD : 0.6;
      while (!this.#eof) {
        const lead = this.#nextTime - now;
        if (lead >= LOOKAHEAD) break;
        if (lead >= minLead && performance.now() - started > 8) break;
        this.#renderChunk();
      }
    }

    #renderChunk() {
      const lib = this.#lib;
      const frames = lib._mid_song_read_wave(this.#song, this.#pcm, CHUNK_FRAMES * 4) / 4;
      if (frames <= 0) { this.#eof = true; return; }

      const pcm = lib.HEAP16.subarray(this.#pcm / 2, this.#pcm / 2 + frames * 2);
      const buffer = this.ctx.createBuffer(2, frames, SAMPLE_RATE);
      const left = buffer.getChannelData(0);
      const right = buffer.getChannelData(1);
      for (let i = 0; i < frames; i++) {
        left[i] = pcm[2 * i] / 32768;
        right[i] = pcm[2 * i + 1] / 32768;
      }
      const source = this.ctx.createBufferSource();
      source.buffer = buffer;
      source.connect(this.#bus);
      source.onended = () => this.#sources.delete(source);
      source.start(this.#nextTime);
      this.#sources.add(source);
      this.#nextTime += frames / SAMPLE_RATE;
    }
  }

  // ───────────────────────── Visualization ─────────────────────────

  const HUES = [328, 200, 45, 150, 265, 15, 180, 95, 230, 0, 300, 60, 170, 350, 215, 120];
  const COLORS = HUES.map(h => ({
    white: `hsl(${h} 90% 66%)`,
    black: `hsl(${h} 75% 48%)`,
    hot: `hsl(${h} 100% 82%)`,
  }));
  const GLOWS = HUES.map(h => {
    const c = document.createElement('canvas');
    c.width = c.height = 64;
    const g = c.getContext('2d');
    const grad = g.createRadialGradient(32, 32, 0, 32, 32, 32);
    grad.addColorStop(0, `hsl(${h} 100% 80% / .9)`);
    grad.addColorStop(0.3, `hsl(${h} 100% 60% / .35)`);
    grad.addColorStop(1, `hsl(${h} 100% 50% / 0)`);
    g.fillStyle = grad;
    g.fillRect(0, 0, 64, 64);
    return c;
  });
  const isBlackKey = pitch => [1, 3, 6, 8, 10].includes(pitch % 12);

  class Visualizer {
    #canvas; #g; #engine;
    #w = 0; #h = 0;
    #keys = [];
    #range = [48, 84];
    #particles = [];
    #cursor = 0;
    #lastPos = 0;
    #drumPulse = 0;
    #freq; #wave; #peaks = [];

    constructor(canvas) {
      this.#canvas = canvas;
      this.#g = canvas.getContext('2d');
    }

    attach(engine) {
      this.#engine = engine;
      this.#freq = new Uint8Array(engine.analyser.frequencyBinCount);
      this.#wave = new Uint8Array(engine.analyser.fftSize);
    }

    setSong(song) {
      this.song = song;
      this.#particles = [];
      this.#cursor = 0;
      this.#lastPos = 0;
      this.#peaks = [];
      let lo = 127, hi = 0;
      for (const n of song?.notes ?? []) {
        if (n.ch === DRUM_CHANNEL) continue;
        lo = Math.min(lo, n.pitch);
        hi = Math.max(hi, n.pitch);
      }
      if (lo > hi) [lo, hi] = [48, 83];
      // round to whole octaves, show at least four
      lo -= lo % 12;
      hi += 11 - (hi % 12);
      while (hi - lo < 47) { if (lo >= 12) lo -= 12; if (hi - lo < 47) hi += 12; }
      this.#range = [lo, Math.min(127, hi)];
      this.#layout();
    }

    resize(w, h) {
      const dpr = Math.min(2, devicePixelRatio || 1);
      this.#canvas.width = Math.round(w * dpr);
      this.#canvas.height = Math.round(h * dpr);
      this.#g.setTransform(dpr, 0, 0, dpr, 0, 0);
      this.#w = w;
      this.#h = h;
      this.#layout();
    }

    #layout() {
      const [lo, hi] = this.#range;
      let whites = 0;
      for (let p = lo; p <= hi; p++) if (!isBlackKey(p)) whites++;
      const ww = this.#w / whites;
      this.#keys = [];
      let i = 0;
      for (let p = lo; p <= hi; p++) {
        this.#keys[p] = isBlackKey(p)
          ? { x: i * ww - ww * 0.31, w: ww * 0.62, black: true }
          : { x: i++ * ww, w: ww, black: false };
      }
    }

    get pixelsPerSecond() { return (this.#h - this.#keyboardHeight) / CONFIG.windowSeconds; }
    get #keyboardHeight() { return clamp(this.#h * 0.2, 36, 110); }
    get animating() { return this.#particles.length > 0 || this.#drumPulse > 0.01; }

    draw(view, pos, dt, playing) {
      if (!this.#w || !this.#h) return;
      const g = this.#g;
      g.globalCompositeOperation = 'source-over';
      g.globalAlpha = 1;
      g.fillStyle = '#0b1026';
      g.fillRect(0, 0, this.#w, this.#h);
      if (view === 'spectrum') this.#drawSpectrum(dt);
      else this.#drawPiano(pos, dt, playing);
    }

    #drawPiano(pos, dt, playing) {
      const g = this.#g;
      const w = this.#w;
      const kh = this.#keyboardHeight;
      const hitY = this.#h - kh;
      const pps = this.pixelsPerSecond;
      const keys = this.#keys;
      const notes = this.song?.notes ?? [];
      const effects = playing && !reducedMotion.matches;

      // octave lines
      g.fillStyle = 'rgb(255 255 255 / .06)';
      for (let p = this.#range[0]; p <= this.#range[1]; p += 12) g.fillRect(keys[p].x, 0, 1, hitY);

      // new note onsets since the last frame; reset after jumps
      if (pos < this.#lastPos || pos - this.#lastPos > 0.5) this.#cursor = firstNoteAt(notes, pos);
      this.#lastPos = pos;
      while (this.#cursor < notes.length && notes[this.#cursor].t <= pos) {
        const n = notes[this.#cursor++];
        if (!effects) continue;
        if (n.ch === DRUM_CHANNEL) this.#drumPulse = Math.max(this.#drumPulse, n.pitch <= 40 ? n.vel : n.vel * 0.35);
        else if (keys[n.pitch]) this.#spawn(keys[n.pitch], hitY, n);
      }

      // drums: glow above the keyboard
      this.#drumPulse *= Math.exp(-dt * 7);
      if (this.#drumPulse > 0.01) {
        const grad = g.createLinearGradient(0, hitY - 140, 0, hitY);
        grad.addColorStop(0, 'rgb(255 65 180 / 0)');
        grad.addColorStop(1, `rgb(255 65 180 / ${0.3 * this.#drumPulse})`);
        g.fillStyle = grad;
        g.fillRect(0, hitY - 140, w, 140);
      }

      // falling notes, drawn batched by color
      const paths = new Map();
      const active = new Map();
      const until = pos + CONFIG.windowSeconds;
      for (let i = firstNoteAt(notes, pos - (this.song?.maxDuration ?? 0)); i < notes.length; i++) {
        const n = notes[i];
        if (n.t > until) break;
        const key = keys[n.pitch];
        if (n.ch === DRUM_CHANNEL || !key || n.t + n.d < pos) continue;
        const sounding = n.t <= pos;
        if (sounding) active.set(n.pitch, n);
        const color = COLORS[n.ch][sounding ? 'hot' : key.black ? 'black' : 'white'];
        const bottom = Math.min(hitY, hitY - (n.t - pos) * pps);
        const top = Math.max(-8, hitY - (n.t + n.d - pos) * pps);
        const height = Math.max(3, bottom - top - 1);
        if (!paths.has(color)) paths.set(color, new Path2D());
        paths.get(color).roundRect(key.x + 1, bottom - height, Math.max(2, key.w - 2), height, Math.min(4, key.w / 3, height / 2));
      }
      for (const [color, path] of paths) {
        g.fillStyle = color;
        g.fill(path);
      }

      this.#drawKeyboard(hitY, kh, active);

      // glow at the hit line
      g.globalCompositeOperation = 'lighter';
      for (const [pitch, n] of active) {
        const key = keys[pitch];
        const size = key.w * 3 + 24;
        const fade = Math.max(0.35, 1 - (pos - n.t) * 1.5);
        g.globalAlpha = fade * (0.4 + 0.6 * n.vel);
        g.drawImage(GLOWS[n.ch], key.x + key.w / 2 - size / 2, hitY - size / 2, size, size);
      }
      this.#drawParticles(dt);
      g.globalCompositeOperation = 'source-over';
      g.globalAlpha = 1;
    }

    #drawKeyboard(y, kh, active) {
      const g = this.#g;
      for (const black of [false, true]) {
        for (let p = this.#range[0]; p <= this.#range[1]; p++) {
          const key = this.#keys[p];
          if (key.black !== black) continue;
          const n = active.get(p);
          const height = black ? kh * 0.62 : kh;
          g.fillStyle = n ? COLORS[n.ch][black ? 'black' : 'white'] : black ? '#141a33' : '#e9ecf8';
          g.fillRect(key.x + (black ? 0 : 0.5), y, key.w - (black ? 0 : 1), height);
        }
      }
      g.fillStyle = '#ff41b4';
      g.fillRect(0, y - 1, this.#w, 2);
    }

    #spawn(key, y, n) {
      const count = 3 + Math.round(n.vel * 6);
      for (let i = 0; i < count && this.#particles.length < CONFIG.maxParticles; i++) {
        this.#particles.push({
          x: key.x + Math.random() * key.w,
          y,
          vx: (Math.random() - 0.5) * 90,
          vy: -(50 + Math.random() * 170 * n.vel),
          life: 1,
          fade: 1.1 + Math.random(),
          size: 5 + Math.random() * 8,
          ch: n.ch,
        });
      }
    }

    #drawParticles(dt) {
      const g = this.#g;
      this.#particles = this.#particles.filter(p => (p.life -= dt * p.fade) > 0);
      for (const p of this.#particles) {
        p.vy += 160 * dt;
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        g.globalAlpha = p.life;
        g.drawImage(GLOWS[p.ch], p.x - p.size / 2, p.y - p.size / 2, p.size, p.size);
      }
    }

    #drawSpectrum(dt) {
      if (!this.#engine) return;
      const g = this.#g;
      const w = this.#w;
      const h = this.#h;
      const { analyser } = this.#engine;
      analyser.getByteFrequencyData(this.#freq);
      analyser.getByteTimeDomainData(this.#wave);

      // bars, logarithmic from 40 Hz to 14 kHz
      const bars = clamp(Math.floor(w / 14), 24, 96);
      const binHz = SAMPLE_RATE / analyser.fftSize;
      const bw = w / bars;
      const base = h * 0.94;
      for (let i = 0; i < bars; i++) {
        const from = 40 * (14000 / 40) ** (i / bars) / binHz;
        const to = 40 * (14000 / 40) ** ((i + 1) / bars) / binHz;
        let level = 0;
        for (let b = Math.floor(from); b <= Math.max(Math.floor(from), Math.ceil(to) - 1); b++) level = Math.max(level, this.#freq[b]);
        level /= 255;
        const height = level * level * h * 0.8;
        const hue = 215 + 115 * (i / bars);
        g.fillStyle = `hsl(${hue} 90% ${45 + 25 * level}%)`;
        g.fillRect(i * bw + 1, base - height, bw - 2, height);
        this.#peaks[i] = Math.max(height, (this.#peaks[i] ?? 0) - 90 * dt);
        g.fillStyle = `hsl(${hue} 100% 85%)`;
        g.fillRect(i * bw + 1, base - this.#peaks[i] - 3, bw - 2, 2);
      }

      // waveform, aligned to a zero crossing so it does not jitter
      const wave = this.#wave;
      let start = 0;
      while (start < 1024 && !(wave[start] < 128 && wave[start + 1] >= 128)) start++;
      g.beginPath();
      for (let i = 0; i < 2048; i += 4) {
        const x = (i / 2044) * w;
        const y = h * 0.2 + ((wave[start + i] - 128) / 128) * h * 0.18;
        if (i) g.lineTo(x, y); else g.moveTo(x, y);
      }
      g.strokeStyle = '#ff8ad0';
      g.lineWidth = 2;
      g.stroke();
    }
  }

  // ───────────────────────── Metadata ─────────────────────────

  // General MIDI instruments, index = program number
  const GM = `Acoustic Grand Piano|Bright Acoustic Piano|Electric Grand Piano|Honky-tonk Piano|Electric Piano 1|Electric Piano 2|Harpsichord|Clavinet|
    Celesta|Glockenspiel|Music Box|Vibraphone|Marimba|Xylophone|Tubular Bells|Dulcimer|
    Drawbar Organ|Percussive Organ|Rock Organ|Church Organ|Reed Organ|Accordion|Harmonica|Tango Accordion|
    Nylon Guitar|Steel Guitar|Jazz Guitar|Clean Guitar|Muted Guitar|Overdriven Guitar|Distortion Guitar|Guitar Harmonics|
    Acoustic Bass|Fingered Bass|Picked Bass|Fretless Bass|Slap Bass 1|Slap Bass 2|Synth Bass 1|Synth Bass 2|
    Violin|Viola|Cello|Contrabass|Tremolo Strings|Pizzicato Strings|Orchestral Harp|Timpani|
    String Ensemble 1|String Ensemble 2|Synth Strings 1|Synth Strings 2|Choir Aahs|Voice Oohs|Synth Voice|Orchestra Hit|
    Trumpet|Trombone|Tuba|Muted Trumpet|French Horn|Brass Section|Synth Brass 1|Synth Brass 2|
    Soprano Sax|Alto Sax|Tenor Sax|Baritone Sax|Oboe|English Horn|Bassoon|Clarinet|
    Piccolo|Flute|Recorder|Pan Flute|Blown Bottle|Shakuhachi|Whistle|Ocarina|
    Square Lead|Sawtooth Lead|Calliope Lead|Chiff Lead|Charang Lead|Voice Lead|Fifths Lead|Bass + Lead|
    New Age Pad|Warm Pad|Polysynth Pad|Choir Pad|Bowed Pad|Metallic Pad|Halo Pad|Sweep Pad|
    Rain FX|Soundtrack FX|Crystal FX|Atmosphere FX|Brightness FX|Goblins FX|Echoes FX|Sci-fi FX|
    Sitar|Banjo|Shamisen|Koto|Kalimba|Bagpipe|Fiddle|Shanai|
    Tinkle Bell|Agogo|Steel Drums|Woodblock|Taiko Drum|Melodic Tom|Synth Drum|Reverse Cymbal|
    Guitar Fret Noise|Breath Noise|Seashore|Bird Tweet|Telephone Ring|Helicopter|Applause|Gunshot`
    .split('|').map(n => n.trim());
  const MAJOR = 'Cb Gb Db Ab Eb Bb F C G D A E B F# C#'.split(' ');
  const MINOR = 'Ab Eb Bb F C G D A E B F# C# G# D# A#'.split(' ');

  const instrumentNames = (meta, ch) => ch === DRUM_CHANNEL
    ? 'Drums'
    : [...(meta.programs.get(ch) ?? [0])].slice(0, 3).map(p => GM[p]).join(', ');

  const formatKey = ({ sharps, minor }) => {
    const name = (minor ? MINOR : MAJOR)[sharps + 7];
    return name && `${name} ${minor ? 'minor' : 'major'}`;
  };

  const formatTempo = bpm => {
    const lo = Math.round(Math.min(...bpm)), hi = Math.round(Math.max(...bpm));
    return lo === hi ? `${lo} BPM` : `${lo}–${hi} BPM`;
  };

  /**
   * Builds the metadata view. All texts come from third-party files and are therefore
   * only added to the page as text nodes, never as HTML.
   */
  function buildInfo(song, meta, duration) {
    const el = (tag, className, ...children) => {
      const node = document.createElement(tag);
      if (className) node.className = className;
      node.append(...children);
      return node;
    };
    const list = el('dl', '');
    const row = (label, values) => {
      values = [values].flat().filter(Boolean);
      if (values.length) list.append(el('dt', '', label), el('dd', '', values.join('\n')));
    };
    const out = el('div', 'info-content', list);

    if (!meta) {
      row('File name', song.name);
      out.append(el('p', 'empty', 'The content of this file is not readable.'));
      return out;
    }

    // per the MIDI standard, the name of the first track is the name of the piece
    const sequenceName = meta.tracks[0]?.name;
    row('Title', meta.titles.length ? meta.titles : sequenceName);
    row('Copyright', meta.copyright);
    row('Text', meta.texts.slice(0, 40));
    if (!list.children.length) {
      out.prepend(el('p', 'empty', 'This file contains no title, copyright or description.'));
    }
    row('File name', song.name);
    row('Also known as', song.alternateNames);
    row('Music', [
      formatTime(duration),
      formatTempo(meta.bpm),
      meta.timeSignature && `${meta.timeSignature} time`,
      meta.keySignature && formatKey(meta.keySignature),
      `${meta.noteCount.toLocaleString('en-US')} notes`,
      `MIDI format ${meta.format}`,
    ].filter(Boolean).join(' · '));
    row('Sections', meta.markers.slice(0, 40).join(' · '));

    // also show tracks without notes: creators like to put their credits in their names
    const rows = meta.tracks.flatMap(t => t.channels.size
      ? [...t.channels].map(([ch, count]) => ({ name: t.name, ch, count }))
      : t.name && t.name !== sequenceName ? [{ name: t.name }] : []);
    if (rows.length) {
      const body = el('tbody', '');
      for (const { name, ch, count } of rows) {
        const dot = el('span', 'dot');
        if (ch !== undefined) dot.style.background = ch === DRUM_CHANNEL ? '#b3bae0' : COLORS[ch].white;
        body.append(el('tr', '',
          el('td', '', dot, name || '–'),
          el('td', '', ch === undefined ? '' : instrumentNames(meta, ch)),
          el('td', 'num', ch === undefined ? '' : String(ch + 1)),
          el('td', 'num', count === undefined ? '' : count.toLocaleString('en-US'))));
      }
      const head = el('tr', '', el('th', '', 'Track'), el('th', '', 'Instrument'), el('th', 'num', 'Channel'), el('th', 'num', 'Notes'));
      out.append(el('table', '', el('thead', '', head), body));
    }
    if (meta.lyrics) out.append(el('h3', '', 'Lyrics'), el('p', 'lyrics', meta.lyrics));
    return out;
  }

  // ───────────────────────── User interface ─────────────────────────

  const ICONS = {
    play: 'M8 5v14l11-7z',
    pause: 'M6 5h4v14H6zM14 5h4v14h-4z',
    next: 'M6 18l8.5-6L6 6zM16 6h2v12h-2z',
    stop: 'M4 11h13v2H4zM18 6h2v12h-2z',
    loop: 'M12 4V1L8 5l4 4V6a6 6 0 0 1 5.3 8.8l1.5 1.5A8 8 0 0 0 12 4zm0 14a6 6 0 0 1-5.3-8.8L5.2 7.7A8 8 0 0 0 12 20v3l4-4-4-4z',
    shuffle: 'M10.600 9.200 5.400 4 4 5.400l5.200 5.200zM14.500 4l2 2L4 18.600 5.400 20 18 7.500l2 2V4zm.3 9.400-1.400 1.400 3.100 3.100-2 2.100H20v-5.500l-2 2z',
    volume: 'M3 9v6h4l5 5V4L7 9zm13.500 3A4.500 4.500 0 0 0 14 8v8a4.500 4.500 0 0 0 2.500-4z',
    mute: 'M3 9v6h4l5 5V4L7 9zm18 .4L19.600 8 17.500 10.100 15.400 8 14 9.400l2.100 2.100L14 13.600 15.400 15l2.100-2.100 2.100 2.100 1.400-1.400-2.100-2.100z',
    piano: 'M3 4h18v16H3zm2 2v12h3v-5H7V6zm5 0v7H9v5h6v-5h-1V6zm7 0v7h-1v5h3V6z',
    spectrum: 'M4 13h3v7H4zM9 8h3v12H9zM14 4h3v16h-3zM19 11h2v9h-2z',
    fullscreen: 'M5 14H3v7h7v-2H5zM3 10h2V5h5V3H3zm16 9h-5v2h7v-7h-2zM14 3v2h5v5h2V3z',
    collapse: 'M7.400 8.600 12 13.200l4.600-4.600L18 10l-6 6-6-6z',
    expand: 'M7.400 15.400 12 10.800l4.600 4.600L18 14l-6-6-6 6z',
    info: 'M12 2a10 10 0 1 0 0 20 10 10 0 0 0 0-20zm1 15h-2v-6h2zm0-8h-2V7h2z',
    close: 'M19 6.400 17.600 5 12 10.600 6.400 5 5 6.400 10.600 12 5 17.600 6.400 19 12 13.400 17.600 19 19 17.600 13.400 12z',
  };
  const END_MODES = {
    stop: { icon: 'stop', label: 'At the end: stop' },
    loop: { icon: 'loop', label: 'At the end: repeat' },
    next: { icon: 'shuffle', label: 'At the end: play a similar piece' },
  };

  const CSS_TEXT = `
    :host { all: initial; position: fixed; inset: auto 0 0 0; z-index: 2147483647;
            color: #eef0fb; font: 14px/1.3 Inter, system-ui, sans-serif; }
    :host([hidden]) { display: none; }
    .dock { display: flex; flex-direction: column; background: #0b1026; border-top: 2px solid #ff41b4;
            box-shadow: 0 -6px 24px rgb(0 0 0 / .35); }
    .stage { height: clamp(180px, 38vh, 440px); position: relative; overflow: hidden; }
    .stage canvas { position: absolute; inset: 0; width: 100%; height: 100%; cursor: grab; touch-action: none; }
    .stage canvas:active { cursor: grabbing; }
    :host([collapsed]:not(:fullscreen)) .stage { display: none; }
    :host(:fullscreen) .dock { height: 100%; }
    :host(:fullscreen) .stage { flex: 1; height: auto; }
    .overlay { position: absolute; inset: 0; overflow: auto; overscroll-behavior: contain; padding: 16px 20px;
               background: rgb(11 16 38 / .78); user-select: text; cursor: auto; }
    .overlay:focus-visible { outline-offset: -2px; }
    .info-content { max-width: 860px; margin: 0 auto; }
    dl { display: grid; grid-template-columns: max-content minmax(0, 1fr); gap: 6px 20px; margin: 0; }
    dt, th { color: #b3bae0; font-weight: 400; }
    dd { margin: 0; white-space: pre-line; overflow-wrap: anywhere; }
    table { width: 100%; margin-top: 18px; border-collapse: collapse; }
    th, td { padding: 5px 12px 5px 0; text-align: left; vertical-align: top; overflow-wrap: anywhere;
             border-bottom: 1px solid rgb(255 255 255 / .14); }
    .num { text-align: right; padding-right: 0; width: 56px; font-variant-numeric: tabular-nums; overflow-wrap: normal; }
    .dot { display: inline-block; width: 9px; height: 9px; margin-right: 8px; border-radius: 50%; }
    h3 { margin: 18px 0 6px; font-size: 14px; font-weight: 600; }
    .lyrics { margin: 0; white-space: pre-line; line-height: 1.5; overflow-wrap: anywhere; }
    .empty { margin: 0 0 12px; color: #d5daf5; }
    .bar { display: flex; align-items: center; gap: 4px; padding: 8px 12px; background: #141a38; }
    .info { width: 210px; min-width: 0; margin: 0 8px 0 4px; }
    .title { font-weight: 600; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .status { color: #b3bae0; font-size: 12px; font-variant-numeric: tabular-nums; }
    .status.error { color: #ff9d9d; }
    .seek { flex: 1; min-width: 120px; height: 40px; position: relative; margin: 0 8px;
            border-radius: 4px; background: #0b1026; cursor: pointer; touch-action: none; }
    .seek canvas { position: absolute; inset: 0; width: 100%; height: 100%; border-radius: 4px; }
    .tip { position: absolute; bottom: calc(100% + 4px); transform: translateX(-50%); padding: 2px 6px;
           border-radius: 4px; background: #ff41b4; color: #1a0212; font-size: 12px; font-weight: 600;
           font-variant-numeric: tabular-nums; pointer-events: none; }
    button { all: unset; box-sizing: border-box; flex: none; width: 36px; height: 36px; padding: 7px;
             border-radius: 6px; cursor: pointer; color: #d5daf5; }
    button:hover { background: #28305c; color: #fff; }
    button[aria-pressed="true"] { background: #39437c; color: #fff; }
    button.main { background: #ff41b4; color: #1a0212; border-radius: 50%; width: 42px; height: 42px; padding: 8px; }
    button.main:hover { background: #ff74c8; }
    button:disabled { opacity: .4; cursor: default; }
    svg { display: block; width: 100%; height: 100%; fill: currentColor; }
    input { width: 84px; accent-color: #ff41b4; cursor: pointer; }
    :focus-visible { outline: 2px solid #fff; outline-offset: 2px; }
    [hidden] { display: none !important; }
    @media (max-width: 860px) {
      .bar { flex-wrap: wrap; }
      .info { flex: 1; width: auto; }
      .seek { order: 9; flex: 1 0 100%; margin: 4px 0 0; }
      input { display: none; }
    }
    @media (max-width: 480px) { .bar { padding: 8px; gap: 0; } .fullscreen { display: none; } }
  `;

  const icon = name => `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="${ICONS[name]}"/></svg>`;
  const formatTime = s => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;

  class PlayerUi {
    engine = null;
    current = null;           // { slug, name } – slug is null for dropped files
    #el = {};
    #vis;
    #preview = null;          // position while seeking
    #wheelTimer = 0;
    #lastVolume = 0.8;
    #frame = 0;
    #lastFrame = 0;
    #lastSecond = -1;
    #minimap = null;

    constructor() {
      this.host = document.createElement('bitmidi-player');
      this.host.hidden = true;
      this.host.toggleAttribute('collapsed', settings.collapsed);
      const root = this.host.attachShadow({ mode: 'open' });
      root.innerHTML = `
        <style>${CSS_TEXT}</style>
        <section class="dock" aria-label="MIDI player">
          <div class="stage">
            <canvas></canvas>
            <div class="overlay" role="region" aria-label="Metadata" tabindex="0" hidden></div>
          </div>
          <div class="bar">
            <button class="main play"></button>
            <button class="next" title="Play a similar piece" aria-label="Play a similar piece">${icon('next')}</button>
            <div class="info"><div class="title"></div><div class="status" role="status"></div></div>
            <div class="seek" role="slider" tabindex="0" aria-label="Position" aria-valuemin="0">
              <canvas></canvas><div class="tip" hidden></div>
            </div>
            <button class="mute"></button>
            <input type="range" min="0" max="1" step="0.01" aria-label="Volume">
            <button class="end"></button>
            <button class="view"></button>
            <button class="details"></button>
            <button class="fullscreen" title="Fullscreen (F)" aria-label="Fullscreen">${icon('fullscreen')}</button>
            <button class="collapse"></button>
            <button class="close" title="Close player" aria-label="Close player">${icon('close')}</button>
          </div>
        </section>`;

      const names = ['dock', 'stage', 'play', 'next', 'title', 'status', 'seek', 'tip', 'mute', 'end', 'view', 'details', 'overlay', 'fullscreen', 'collapse', 'close'];
      for (const n of names) this.#el[n] = root.querySelector('.' + n);
      this.#el.canvas = root.querySelector('.stage canvas');
      this.#el.map = root.querySelector('.seek canvas');
      this.#el.volume = root.querySelector('input');
      this.#el.volume.value = settings.volume;
      this.#vis = new Visualizer(this.#el.canvas);

      this.#bindControls(root);
      this.#bindScrubbing();
      this.#refreshButtons();
      document.body.append(this.host);
      document.addEventListener('fullscreenchange', () => this.#refreshButtons());
      new ResizeObserver(() => this.#resize()).observe(this.#el.dock);
    }

    get open() { return !this.host.hidden; }
    get position() { return this.#preview ?? this.engine?.position ?? 0; }

    // ── Playback ──

    /** Must be called synchronously from a user action (autoplay blocking). */
    async start(song, getBytes) {
      if (!this.engine) {
        this.engine = new Engine(settings.volume);
        this.engine.onEnded = () => this.#ended();
        this.engine.onProgress = (n, total) => this.#setStatus(`Loading instruments ${n}/${total}`);
        this.#vis.attach(this.engine);
      }
      this.engine.cancelLoad();
      this.engine.unload();
      this.current = song;
      this.#preview = null;
      this.#minimap = null;
      this.#vis.setSong(null);
      this.#el.overlay.replaceChildren();
      this.host.hidden = false;
      this.#el.title.textContent = this.#el.title.title = song.name;
      this.#setStatus('Loading …');
      this.#refreshButtons();
      this.#resize();

      try {
        await this.engine.init();
      } catch (err) {
        if (this.current === song) this.close();
        throw err;                                // caller falls back to the original player
      }
      try {
        const bytes = await getBytes();
        if (this.current !== song || !await this.engine.load(bytes)) return;
        let parsed = null;
        try {
          parsed = parseMidi(bytes);
          this.#vis.setSong(parsed);
        } catch (err) {
          console.warn('[BitMidi Player] Notes not readable, sound only:', err);
        }
        this.#el.overlay.replaceChildren(buildInfo(song, parsed?.meta, this.engine.duration));
        this.#el.overlay.scrollTop = 0;
        this.#buildMinimap();
        this.#el.seek.setAttribute('aria-valuemax', Math.round(this.engine.duration));
        this.#lastSecond = -1;
        this.engine.play();
        this.#stateChanged();
      } catch (err) {
        if (this.current !== song) return;
        console.error('[BitMidi Player]', err);
        this.engine.unload();
        this.#setStatus(`Error: ${err.message}`, true);
        this.#stateChanged();
      }
    }

    toggle() {
      if (!this.engine?.loaded) return;
      if (this.engine.playing) this.engine.pause(); else this.engine.play();
      this.#stateChanged();
    }

    seek(time) {
      if (!this.engine?.loaded) return;
      this.engine.seek(time);
      this.#preview = null;
      this.#invalidate();
    }

    close() {
      if (document.fullscreenElement === this.host) document.exitFullscreen();
      this.engine?.cancelLoad();
      this.engine?.unload();
      this.current = null;
      this.host.hidden = true;
      document.body.style.paddingBottom = '';
      this.#stateChanged();
    }

    #ended() {
      if (settings.endMode === 'loop') {
        this.engine.seek(0);
        this.engine.play();
      } else if (settings.endMode === 'next' && this.current?.slug) {
        site.playRelated();
      }
      this.#stateChanged();
    }

    #stateChanged() {
      this.#refreshButtons();
      site.syncIcon(this.engine?.playing ? this.current?.slug : null);
      this.#invalidate();
    }

    // ── Controls ──

    #bindControls(root) {
      const el = this.#el;
      const actions = {
        play: () => this.toggle(),
        next: () => site.playRelated(),
        mute: () => this.toggleMute(),
        end: () => {
          const modes = Object.keys(END_MODES);
          settings.endMode = modes[(modes.indexOf(settings.endMode) + 1) % modes.length];
        },
        view: () => this.toggleView(),
        details: () => this.toggleInfo(),
        fullscreen: () => this.toggleFullscreen(),
        collapse: () => {
          settings.collapsed = !settings.collapsed;
          this.host.toggleAttribute('collapsed', settings.collapsed);
        },
        close: () => this.close(),
      };
      root.addEventListener('click', e => {
        const button = e.target.closest('button');
        if (!button) return;
        const name = Object.keys(actions).find(n => button === el[n]);
        actions[name]?.();
        if (e.detail) button.blur();              // after a mouse click, space should mean pause again
        saveSettings();
        this.#refreshButtons();
        this.#invalidate();
      });
      el.volume.addEventListener('input', () => this.#setVolume(+el.volume.value));
      el.volume.addEventListener('pointerup', () => el.volume.blur());
    }

    #setVolume(v) {
      settings.volume = v;
      this.#el.volume.value = v;
      if (this.engine) this.engine.volume = v;
      saveSettings();
      this.#refreshButtons();
    }

    toggleMute() {
      if (settings.volume > 0) {
        this.#lastVolume = settings.volume;
        this.#setVolume(0);
      } else {
        this.#setVolume(this.#lastVolume);
      }
    }

    toggleView() {
      settings.view = settings.view === 'piano' ? 'spectrum' : 'piano';
      saveSettings();
      this.#refreshButtons();
      this.#invalidate();
    }

    toggleInfo() {
      // in a collapsed view the layer would be invisible: then expand and show it
      const stageHidden = settings.collapsed && !document.fullscreenElement;
      settings.info = stageHidden || !settings.info;
      if (stageHidden) {
        settings.collapsed = false;
        this.host.toggleAttribute('collapsed', false);
      }
      saveSettings();
      this.#refreshButtons();
      this.#invalidate();
    }

    toggleFullscreen() {
      if (document.fullscreenElement) document.exitFullscreen();
      else this.host.requestFullscreen?.().catch(() => {});
    }

    #bindScrubbing() {
      const { seek, canvas, tip, stage } = this.#el;
      const duration = () => this.engine?.duration ?? 0;
      const ready = () => Boolean(this.engine?.loaded);
      const preview = t => {
        this.#preview = clamp(t, 0, duration());
        this.#invalidate();
      };

      // timeline
      const timeAt = e => {
        const r = seek.getBoundingClientRect();
        return clamp((e.clientX - r.left) / r.width, 0, 1) * duration();
      };
      const showTip = e => {
        const t = timeAt(e);
        tip.hidden = false;
        tip.textContent = formatTime(t);
        tip.style.left = `${(t / duration()) * 100}%`;
      };
      seek.addEventListener('pointerdown', e => {
        if (!ready() || e.button !== 0) return;
        seek.setPointerCapture(e.pointerId);
        preview(timeAt(e));
        showTip(e);
      });
      seek.addEventListener('pointermove', e => {
        if (!ready()) return;
        showTip(e);
        if (seek.hasPointerCapture(e.pointerId)) preview(timeAt(e));
      });
      seek.addEventListener('pointerup', e => {
        if (!seek.hasPointerCapture(e.pointerId)) return;
        this.seek(timeAt(e));
        if (e.pointerType !== 'mouse') tip.hidden = true;
        seek.blur();
      });
      seek.addEventListener('pointercancel', () => { this.#preview = null; tip.hidden = true; });
      seek.addEventListener('pointerleave', () => { tip.hidden = true; });

      // view: click = pause, drag = seek (downwards = forwards, the way the notes fall)
      let drag = null;
      canvas.addEventListener('pointerdown', e => {
        if (!ready() || e.button !== 0) return;
        canvas.setPointerCapture(e.pointerId);
        drag = { x: e.clientX, y: e.clientY, from: this.position, moved: false };
      });
      canvas.addEventListener('pointermove', e => {
        if (!drag) return;
        const piano = settings.view === 'piano';
        const delta = piano ? e.clientY - drag.y : drag.x - e.clientX;
        if (!drag.moved && Math.abs(delta) < 5) return;
        drag.moved = true;
        preview(drag.from + delta / (piano ? this.#vis.pixelsPerSecond : 40));
      });
      canvas.addEventListener('pointerup', () => {
        if (!drag) return;
        if (drag.moved) this.seek(this.#preview); else this.toggle();
        drag = null;
      });
      canvas.addEventListener('pointercancel', () => { drag = null; this.#preview = null; });

      // mouse wheel: preview follows immediately, the jump happens once the wheel rests
      const onWheel = e => {
        if (!ready() || e.ctrlKey) return;
        e.preventDefault();
        const notches = e.deltaMode === 0 ? e.deltaY / 100 : e.deltaMode === 1 ? e.deltaY / 3 : e.deltaY;
        preview(this.position + notches * CONFIG.wheelStep);
        clearTimeout(this.#wheelTimer);
        this.#wheelTimer = setTimeout(() => {
          if (this.#preview !== null && !drag) this.seek(this.#preview);
        }, 140);
      };
      stage.addEventListener('wheel', onWheel, { passive: false });
      this.#el.overlay.addEventListener('wheel', e => e.stopPropagation());   // there the wheel scrolls the text
      seek.addEventListener('wheel', onWheel, { passive: false });
    }

    // ── Rendering ──

    #setStatus(text, isError = false) {
      this.#el.status.textContent = text;
      this.#el.status.classList.toggle('error', isError);
    }

    #refreshButtons() {
      const el = this.#el;
      const set = (button, iconName, label, key = '') => {
        if (button.dataset.icon !== iconName) {
          button.dataset.icon = iconName;
          button.innerHTML = icon(iconName);
        }
        button.setAttribute('aria-label', label);
        button.title = key ? `${label} (${key})` : label;
      };
      const playing = this.engine?.playing;
      set(el.play, playing ? 'pause' : 'play', playing ? 'Pause' : 'Play', 'Space');
      el.play.disabled = !this.engine?.loaded;
      el.next.disabled = !this.current?.slug;
      set(el.mute, settings.volume > 0 ? 'volume' : 'mute', settings.volume > 0 ? 'Mute' : 'Unmute', 'M');
      const end = END_MODES[settings.endMode] ?? END_MODES.stop;
      set(el.end, end.icon, end.label);
      const piano = settings.view === 'piano';
      set(el.view, piano ? 'spectrum' : 'piano', piano ? 'Show spectrum' : 'Show piano', 'V');
      const infoVisible = settings.info && (!settings.collapsed || Boolean(document.fullscreenElement));
      set(el.details, 'info', infoVisible ? 'Hide metadata' : 'Show metadata', 'I');
      el.details.setAttribute('aria-pressed', infoVisible);
      el.overlay.hidden = !settings.info;
      set(el.collapse, settings.collapsed ? 'expand' : 'collapse', settings.collapsed ? 'Expand view' : 'Collapse view');
    }

    #resize() {
      if (!this.open) return;
      const { dock, stage, map } = this.#el;
      this.#vis.resize(stage.clientWidth, stage.clientHeight);
      const dpr = Math.min(2, devicePixelRatio || 1);
      map.width = Math.round(map.clientWidth * dpr);
      map.height = Math.round(map.clientHeight * dpr);
      this.#buildMinimap();
      if (!document.fullscreenElement) document.body.style.paddingBottom = `${dock.offsetHeight}px`;
      this.#invalidate();
    }

    /** Pre-renders the whole piece in miniature; serves as the timeline background. */
    #buildMinimap() {
      const { map } = this.#el;
      const notes = this.#vis.song?.notes;
      this.#minimap = null;
      if (!notes?.length || !map.width || !this.engine?.duration) return;
      const c = document.createElement('canvas');
      c.width = map.width;
      c.height = map.height;
      const g = c.getContext('2d');
      let lo = 127, hi = 0;
      for (const n of notes) { lo = Math.min(lo, n.pitch); hi = Math.max(hi, n.pitch); }
      const sx = c.width / this.engine.duration;
      const sy = (c.height - 6) / Math.max(12, hi - lo + 1);
      for (const n of notes) {
        g.fillStyle = n.ch === DRUM_CHANNEL ? 'rgb(255 255 255 / .25)' : COLORS[n.ch].white;
        g.fillRect(n.t * sx, c.height - 3 - (n.pitch - lo + 1) * sy, Math.max(1, n.d * sx), Math.max(1, sy));
      }
      this.#minimap = c;
    }

    #drawSeekbar(pos) {
      const { map } = this.#el;
      const g = map.getContext('2d');
      const { width: w, height: h } = map;
      const x = this.engine?.duration ? (pos / this.engine.duration) * w : 0;
      g.clearRect(0, 0, w, h);
      g.fillStyle = 'rgb(255 65 180 / .18)';
      g.fillRect(0, 0, x, h);
      if (this.#minimap) {
        g.globalAlpha = 0.4;
        g.drawImage(this.#minimap, 0, 0);
        g.globalAlpha = 1;
        if (x >= 1) g.drawImage(this.#minimap, 0, 0, x, h, 0, 0, x, h);
      }
      g.fillStyle = '#fff';
      g.fillRect(clamp(x - 1, 0, w - 2), 0, 2, h);
    }

    #invalidate() {
      if (this.#frame || !this.open) return;
      this.#frame = requestAnimationFrame(now => this.#tick(now));
    }

    #tick(now) {
      this.#frame = 0;
      if (!this.open) return;
      const dt = clamp((now - this.#lastFrame) / 1000, 0, 0.05);
      this.#lastFrame = now;
      const playing = Boolean(this.engine?.playing);
      const pos = this.position;

      if (!settings.collapsed || document.fullscreenElement) {
        this.#vis.draw(settings.view, pos, dt, playing && this.#preview === null);
      }
      this.#drawSeekbar(pos);
      if (this.engine?.loaded && Math.floor(pos) !== this.#lastSecond) {
        this.#lastSecond = Math.floor(pos);
        const text = `${formatTime(pos)} / ${formatTime(this.engine.duration)}`;
        this.#el.status.removeAttribute('role');  // do not read out the running time
        this.#setStatus(text);
        this.#el.seek.setAttribute('aria-valuenow', this.#lastSecond);
        this.#el.seek.setAttribute('aria-valuetext', text);
      }
      if (playing || (this.#vis.animating && settings.view === 'piano' && !settings.collapsed)) this.#invalidate();
    }
  }

  // ───────────────────────── BitMidi integration ─────────────────────────
  // The site puts store, dispatch and update on window. Should they be missing,
  // download link and title from the DOM are enough for playback.

  const site = {
    useOriginal: false,

    findMidi(slug, playLink) {
      const midi = window.store?.data?.midis?.[slug];
      if (midi?.downloadUrl) return { slug, name: midi.name, url: midi.downloadUrl, alternateNames: midi.alternateNames };
      const link = document.querySelector('#root a[download][href*="/uploads/"]');
      return link && { slug, name: link.download || playLink?.title.slice(5) || slug, url: link.href };
    },

    async play(midi) {
      this.stopOriginal();
      try {
        await ui.start({ slug: midi.slug, name: midi.name, alternateNames: midi.alternateNames }, async () => {
          const res = await fetch(midi.url);
          if (!res.ok) throw new Error(`Could not load MIDI file (HTTP ${res.status})`);
          // update the site's play counter, as the original player does
          fetch(`/api/midi/play?slug=${encodeURIComponent(midi.slug)}`).catch(() => {});
          return new Uint8Array(await res.arrayBuffer());
        });
      } catch (err) {
        console.error('[BitMidi Player] Synth unavailable, using the original player:', err);
        this.useOriginal = true;
        window.dispatch?.('MIDI_PLAY_PAUSE', midi.slug);
      }
    },

    async playRelated() {
      const slug = ui.current?.slug;
      if (!slug) return;
      let related = window.store?.views?.related?.[slug]?.map(s => window.store.data.midis[s]);
      if (!related) {
        try {
          const res = await fetch(`/api/midi/get?slug=${encodeURIComponent(slug)}`);
          related = (await res.json()).result?.related;
        } catch { /* handled below */ }
      }
      related = related?.filter(m => m?.downloadUrl);
      if (!related?.length || ui.current?.slug !== slug) return;
      const midi = related[Math.floor(Math.random() * related.length)];
      // only navigate if still on the page of the current piece
      if (currentSlug() === slug) window.dispatch?.('LOCATION_PUSH', `/${midi.slug}`);
      this.play({ slug: midi.slug, name: midi.name, url: midi.downloadUrl, alternateNames: midi.alternateNames });
    },

    /** In case the original player was started before the script. */
    stopOriginal() {
      const running = window.store?.player?.currentSlug;
      if (running && !ui.current) window.dispatch?.('MIDI_PLAY_PAUSE', running);
    },

    /** Makes the site's play/stop button reflect our state. */
    syncIcon(slug) {
      const player = window.store?.player;
      if (!player || this.useOriginal || player.currentSlug === (slug ?? null)) return;
      player.currentSlug = slug ?? null;
      window.update?.();
    },
  };

  const currentSlug = () => decodeURIComponent(location.pathname.slice(1));
  const ui = new PlayerUi();

  // intercept clicks on the play links before the site sees them
  document.addEventListener('click', e => {
    if (site.useOriginal || e.button !== 0) return;
    const link = e.target.closest?.('#root a[title^="Play "]:not([href])');
    if (!link) return;
    const slug = currentSlug();
    if (ui.current?.slug === slug && ui.engine?.loaded) {
      e.stopPropagation();
      e.preventDefault();
      ui.toggle();
      return;
    }
    const midi = site.findMidi(slug, link);
    if (!midi) return;                            // unknown structure: the original takes over
    e.stopPropagation();
    e.preventDefault();
    site.play(midi);
  }, true);

  // dropped MIDI files
  window.addEventListener('drop', e => {
    const file = e.dataTransfer?.files?.[0];
    if (!file || site.useOriginal) return;
    e.preventDefault();
    e.stopImmediatePropagation();
    document.body.classList.remove('drag');
    site.stopOriginal();
    ui.start({ slug: null, name: file.name }, async () => new Uint8Array(await file.arrayBuffer()))
      .catch(err => console.error('[BitMidi Player]', err));
  }, true);

  window.addEventListener('keydown', e => {
    if (!ui.open || e.ctrlKey || e.altKey || e.metaKey || e.shiftKey) return;
    const target = e.composedPath()[0];
    if (target.matches?.('input, textarea, select, [contenteditable]')) return;
    if (e.key === ' ' && target.matches?.('button')) return;
    const step = CONFIG.seekStep;
    const action = {
      ' ': () => ui.toggle(),
      ArrowLeft: () => ui.seek(ui.position - step),
      ArrowRight: () => ui.seek(ui.position + step),
      m: () => ui.toggleMute(),
      v: () => ui.toggleView(),
      i: () => ui.toggleInfo(),
      f: () => ui.toggleFullscreen(),
    }[e.key];
    if (!action) return;
    e.preventDefault();
    action();
  }, true);
})();
