<svelte:options runes={false} />

<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import { run, say, text } from './run.js';
	import { f3 } from './helpers.svelte.js';

	run(16, () => setContext('a', 2));
	run(18, () => onMount(() => {
		run(17, () => getContext('a'));
	}));
</script>

{text(() => {
	f3();
	run(23, () => onDestroy(() => {
		say(22);
	}));
})}
