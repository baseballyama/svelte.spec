<svelte:options runes={true} />

<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { act, deriveds, run } from './run.js';
	import { states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';

	let { children } = $props();
	const d0 = $derived.by(() => {
		states.now[0];
		f1();
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
</script>

<i use:act={() => {
	run(7, () => hasContext('b'));
}}></i>
{@render children?.()}
<i use:act={() => {
	run(8, () => getAllContexts());
}}></i>
