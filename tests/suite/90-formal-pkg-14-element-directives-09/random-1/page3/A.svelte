<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<section {@attach fns.d3} style:color={c ? "red" : null}>{#each xs as x (x)}<i {@attach n % 2 ? fns.d4 : f} {@attach n % 2 ? fns.d5 : f} class:on={c}>{x}</i>{/each}<div {@attach n % 2 ? fns.d6 : f} style:color={c ? "red" : null}>texttext</div><svelte:element this={t} use:fns.d9 {@attach n % 2 ? fns.d10 : f} {@attach c && fns.d11} data-n={n}>text{n}</svelte:element></section>
