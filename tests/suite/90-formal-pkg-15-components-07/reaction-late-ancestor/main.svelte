<svelte:options runes={true} />

<script>
	import { mount, setContext } from 'svelte';
	import { reset, run } from './run.js';
	import { resetState } from './state.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 1));
	mount(C1, { target: document.createElement('div') });
	run(5, () => setContext('a', 2));
	run(6, () => setContext('b', 3));
</script>
