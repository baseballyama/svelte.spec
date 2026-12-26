<svelte:options runes={true} />

<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { act, deriveds, run, say } from './run.js';
	import { states } from './state.svelte.js';
	import { f10, f9 } from './helpers.svelte.js';

	let { children } = $props();
	const d1 = $derived.by(() => {
		states.now[1];
		f9();
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
	run(43, () => onMount(() => {
		run(41, () => getContext('b'));
		return () => {
			say(42);
		};
	}));
	run(44, () => hasContext('b'));
</script>

{@render children?.()}
{@render children?.()}
<i use:act={() => {
	f10();
	deriveds[0]?.();
}}></i>
