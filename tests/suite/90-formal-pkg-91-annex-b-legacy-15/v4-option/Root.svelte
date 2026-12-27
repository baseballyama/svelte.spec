<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { M, t, text, setM } from './h.js';
	import Root1 from './Root1.svelte';
	let { a: v0 = 'fallback', b: v1 } = $props();
	setM(0, text(M[0]) + text('I'));
	const v2 = getContext('k');
	setContext('m', 'root');
</script>

<svelte:head><meta name={v1} /><title>{text('t-') + text(v0)}</title></svelte:head><p>{v0}|{v1}|{v2}|{hasContext('k')}|{[...getAllContexts().keys()]}|{M[0]}</p><Root1 n={v1} />
