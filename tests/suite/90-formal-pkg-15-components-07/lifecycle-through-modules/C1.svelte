<svelte:options runes={true} />

<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { run, say } from './run.js';
	import { f2 } from './helpers.svelte.js';
	import C2 from './C2.svelte';

	run(5, () => setContext('a', 1));
	run(8, () => onMount(() => {
		run(6, () => getContext('a'));
		return () => {
			say(7);
		};
	}));
	f2();
	$effect(() => {
		run(16, () => getContext('a'));
	});
</script>

<C2 />
