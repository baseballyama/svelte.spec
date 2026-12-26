<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { reset, run } from './run.js';
	import { resetState } from './state.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 1));
</script>

<C1 />
