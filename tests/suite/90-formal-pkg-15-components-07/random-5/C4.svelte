<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { deriveds, run, say } from './run.js';
	import { states } from './state.svelte.js';

	let { children } = $props();
	run(13, () => onMount(() => {
		states.now[1];
		run(11, () => getContext('b'));
		return () => {
			say(12);
		};
	}));
	const d3 = $derived.by(() => {
		states.now[0];
		run(14, () => getAllContexts());
		return {};
	});
	deriveds[3] = () => d3;
	deriveds[3]?.();
</script>

{@render children?.()}
