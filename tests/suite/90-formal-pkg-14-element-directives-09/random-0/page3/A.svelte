<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	import B from './B.svelte';
	let { n, c, t, u, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}><div {@attach c && fns.d13} {@attach n % 2 ? fns.d14 : f} data-n={n}><b {@attach fns.d15} {@attach fns.d16}></b><b></b></div></B>
