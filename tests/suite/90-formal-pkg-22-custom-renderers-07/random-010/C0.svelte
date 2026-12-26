<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { oops } from './record.js';
	let { s, t, b, c, l, e, f } = $props();
</script>
<section>{#if c}g4{s}{:else}{s}{t}{t}{/if}<C1 s={s} t={t} b={b} c={c} l={l} e={e} f={f} /></section><C2 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />{#if b}<C3 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>m9{s}{s}</C3><C4 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />{#if b}c4{t}{:else}{oops(f, 'f')}{t}{s}{/if}{/if}
