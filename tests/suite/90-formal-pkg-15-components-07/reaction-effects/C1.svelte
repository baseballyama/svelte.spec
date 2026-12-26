<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, hasContext, onMount, setContext } from 'svelte';
	import { act, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C2 from './C2.svelte';

	run(1, () => setContext('b', 2));
	$effect(() => {
		states.now[0];
		run(2, () => getContext('a'));
		run(3, () => getContext('b'));
		run(4, () => hasContext('c'));
		$effect(() => {
			states.now[1];
			run(5, () => getContext('b'));
		});
	});
	$effect.pre(() => {
		states.now[0];
		run(6, () => getContext('a'));
		f1();
	});
	run(9, () => onMount(() => {
		states.now[0];
		run(8, () => getAllContexts());
	}));
</script>

<i {@attach () => {
	states.now[1];
	run(11, () => getAllContexts());
}}></i>
<i use:act={() => {
	states.now[1];
	run(12, () => getContext('b'));
}}></i>
<C2 />
{text(() => {
	states.now[0];
	run(10, () => getAllContexts());
})}
