<svelte:options customRenderer="./a.js" />
<script>
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import { caught } from './record.js';
	import { oops } from './record.js';
	let { s, t, b, c, l, e, f } = $props();
</script>
<section><section>{t}</section><C5 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>{s}p7{oops(e, 'e')}</C5></section><svelte:boundary onerror={caught}><C6 s={s} t={t} b={b} c={c} l={l} e={e} f={f} /><C7 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>{t}{s}</C7>{#snippet failed(error)}failed {error.message}g7o6x2{/snippet}</svelte:boundary>
