<svelte:options runes={true} />

<script>
	import { getContext, onMount } from 'svelte';
	import { run, say } from './run.js';

	run(16, () => onMount(() => {
		say(15);
	}));
	run(17, () => getContext('a'));
</script>
