<svelte:options runes />
<script>
	import B from './B.svelte';
	let { n, c, t, u, f, xs, fns } = $props();
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}><div {@attach c && fns.d13} {@attach n % 2 ? fns.d14 : f} data-n={n}><b {@attach fns.d15} {@attach fns.d16}></b><b></b></div></B>
