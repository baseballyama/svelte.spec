<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, onDestroy, onMount, setContext } from 'svelte';
	import { deriveds, run, say, text } from './run.js';
	import { f2 } from './helpers.svelte.js';

	run(5, () => setContext('a', 1));
	const d1 = $derived.by(() => {
		run(7, () => onDestroy(() => {
			say(6);
		}));
		run(10, () => onMount(() => {
			run(8, () => getAllContexts());
			return () => {
				say(9);
			};
		}));
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
</script>

{text(() => {
	run(13, () => onMount(() => {
		run(11, () => getContext('a'));
		return () => {
			say(12);
		};
	}));
	f2();
})}
