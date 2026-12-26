<svelte:options runes={true} />

<script>
	import { getContext } from 'svelte';
	import { run } from './run.js';
	import { f6 } from './helpers.svelte.js';

	f6();
	run(27, () => getContext('a'));
</script>
