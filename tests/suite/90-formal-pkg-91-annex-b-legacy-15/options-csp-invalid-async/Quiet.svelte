<svelte:options runes />

<script>
	import { getContext, getAllContexts, setContext } from 'svelte';
	import { t, text } from './h.js';
	import Quiet1 from './Quiet1.svelte';
	let { a: v0 = 'fallback', b: v1 } = $props();
	const v2 = getContext('k');
	setContext('m', 'root');
</script>

<svelte:head><meta name={v1} /><title>{text('t-') + text(v0)}</title></svelte:head><p>{v0}|{v1}|{v2}|{[...getAllContexts().keys()]}</p><Quiet1 n={v1} />
