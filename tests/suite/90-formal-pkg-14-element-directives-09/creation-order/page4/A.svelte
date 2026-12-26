<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, f, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#if n % 2}<svelte:element this={t} {@attach fns.d31}>{n}</svelte:element>{#if n % 2}text{n}{/if}{:else}{#if n % 2}<b {@attach n % 2 ? fns.d35 : f}></b>{/if}{/if}<svelte:element this={t} style:color={c ? "red" : null}><section data-n={n}><b {@attach fns.d36} style:color={c ? "red" : null}></b></section><section {@attach fns.d37} class:on={c}>texttext</section></svelte:element>{#key n}<section {@attach c && fns.d44} {@attach fns.d45} class:on={c}>text{n}</section>{#key n}<b {@attach c && fns.d47}></b>{/key}{/key}
