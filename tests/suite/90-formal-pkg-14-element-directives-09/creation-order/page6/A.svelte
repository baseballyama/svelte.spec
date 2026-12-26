<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#key n}{#if n % 2}<b use:fns.d26 style:color={c ? "red" : null}></b>{:else}{n}text{/if}{#if !c}text{:else}text{/if}{#each xs as x (x)}<i>{x}</i>{/each}{/key}
