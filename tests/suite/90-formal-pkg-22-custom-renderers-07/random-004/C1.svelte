<svelte:options customRenderer="./a.js" />
<script>
	import C2 from './C2.svelte';
	let { s, t, b, c, l, e, f } = $props();
</script>
<C2 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>{s}{s}</C2>
