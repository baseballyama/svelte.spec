<svelte:options runes={true} />

<script>
	import { getAllContexts, mount, setContext } from 'svelte';
	import { run } from './run.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	run(5, () => setContext('own', 2));
	run(6, () => getAllContexts());
	mount(C3, { target: document.createElement('div') });
</script>

<C5 />
