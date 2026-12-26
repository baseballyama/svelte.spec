<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#each xs as x (x)}<i {@attach fns.d3} {@attach fns.d4} {@attach n % 2 ? fns.d5 : f} data-n={n}>{x}</i><section {@attach c && fns.d6} data-n={n}><b {@attach c && fns.d7}></b><b data-n={n}></b></section>{/each}{#each xs as x (x)}<i {@attach n % 2 ? fns.d8 : f} {@attach c && fns.d9}>{x}</i>{/each}<div {@attach fns.d10} data-n={n}>{#if !c}{n}text{/if}<svelte:element this={u} {@attach n % 2 ? fns.d15 : f} style:color={c ? "red" : null}>text<b {@attach fns.d18}></b></svelte:element></div>
