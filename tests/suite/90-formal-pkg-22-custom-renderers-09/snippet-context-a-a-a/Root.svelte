<svelte:options customRenderer="./a.js" />
<script>
	import { getContext, setContext } from 'svelte';
	import { cat } from './record.js';
	import Box from './Box.svelte';
	import Deep from './Deep.svelte';
	import Inner from './Inner.svelte';
	import Late from './Late.svelte';
	import Leaf from './Leaf.svelte';
	let { on } = $props();
	const m = getContext('m');
	setContext('r', cat('R', m));
</script>
<Box on={on}>{#snippet children(p)}<s>{p}</s><Leaf /><Inner q={p}>{#snippet row(p)}<Deep />{p}{/snippet}</Inner>{#if p}<Late />{/if}{/snippet}</Box>
