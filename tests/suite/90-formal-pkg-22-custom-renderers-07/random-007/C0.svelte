<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	let { s, t, b, c, l, e, f, children } = $props();
</script>
r6{@render children()}<C1 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />
