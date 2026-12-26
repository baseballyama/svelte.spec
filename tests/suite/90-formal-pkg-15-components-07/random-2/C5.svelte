<svelte:options runes={true} />

<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f2 } from './helpers.svelte.js';

	let { children } = $props();
	const d1 = $derived.by(() => {
		states.now[1];
		f2();
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
</script>

{@render children?.()}
{text(() => {
	states.now[1];
	run(15, () => getAllContexts());
	deriveds[1]?.();
})}
{text(() => {
	states.now[1];
	run(16, () => hasContext('a'));
})}
