<svelte:options runes={true} />

<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';

	let { children } = $props();
	const d2 = $derived.by(() => {
		states.now[1];
		run(30, () => getAllContexts());
		return {};
	});
	deriveds[2] = () => d2;
	deriveds[2]?.();
</script>

{@render children?.()}
{text(() => {
	states.now[1];
	run(31, () => hasContext('b'));
	deriveds[0]?.();
})}
{text(() => {
	states.now[1];
	run(32, () => getAllContexts());
})}
