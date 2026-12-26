<svelte:options runes={false} />

<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';
	import { f3 } from './helpers.svelte.js';
	import C6 from './C6.svelte';

	f3();
	run(16, () => setContext('c', 3));
</script>

<C6 />
