<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';

	run(3, () => setContext('c', 0));
</script>
