<svelte:options runes={true} />

<script>
	import { getContext, setContext } from 'svelte';
	import { deriveds, run, text } from './run.js';

	run(6, () => setContext('a', 2));
	run(7, () => setContext('b', 2));
	deriveds[0]?.();
	run(8, () => getContext('a'));
	$effect(() => {
		deriveds[1]?.();
		run(9, () => getContext('a'));
	});
</script>

{text(() => {
	deriveds[0]?.();
	run(10, () => getContext('b'));
})}
