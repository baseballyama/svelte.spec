<svelte:options runes={true} />

<script>
	import { getAllContexts, mount, setContext } from 'svelte';
	import { act, deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f1, f3 } from './helpers.svelte.js';
	import C3 from './C3.svelte';

	let { children } = $props();
	run(5, () => setContext('a', 2));
	const d1 = $derived.by(() => {
		states.now[1];
		f1();
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
	const d2 = $derived.by(() => {
		states.now[0];
		run(7, () => getAllContexts());
		return {};
	});
	deriveds[2] = () => d2;
	deriveds[2]?.();
</script>

<i use:act={() => {
	states.now[0];
	run(8, () => getAllContexts());
	mount(C3, { target: document.createElement('div') });
}}></i>
{@render children?.()}
{text(() => {
	f3();
})}
