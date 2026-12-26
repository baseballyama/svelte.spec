<svelte:options customRenderer="./z.js" />
<script>
	import C4 from './C4.svelte';
	let { s, t, b, c, l, e, f } = $props();
</script>
<C4 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>{t}{s}</C4>
