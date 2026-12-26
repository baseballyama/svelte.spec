<svelte:options customRenderer="./a.js" />
<script>
	import C3 from './C3.svelte';
	import { caught } from './record.js';
	let { s, t, b, c, l, e, f, children } = $props();
</script>
<C3 s={s} t={t} b={b} c={c} l={l} e={e} f={f} /><svelte:boundary onerror={caught}>{t}{#snippet failed(error)}failed {error.message}{s}{/snippet}</svelte:boundary>{@render children()}
