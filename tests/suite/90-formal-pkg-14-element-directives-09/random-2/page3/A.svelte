<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, xs, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#if n % 2}{#if n % 2}{n}<b {@attach c && fns.d51} {@attach fns.d52} class:on={c}></b>{n}{:else}<b {@attach fns.d54}></b>{/if}{@render children()}{/if}{#each xs as x (x)}<i class:on={c}>{x}</i>{/each}
