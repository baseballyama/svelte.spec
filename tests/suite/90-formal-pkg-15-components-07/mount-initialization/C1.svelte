<svelte:options runes={true} />

<script>
	import { getAllContexts, mount, setContext } from 'svelte';
	import { run } from './run.js';
	import { f1 } from './helpers.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';

	run(1, () => setContext('b', 1));
	mount(C2, { target: document.createElement('div') });
	f1();
	mount(C6, { target: document.createElement('div'), context: new Map([['z', 9]]) });
	run(11, () => getAllContexts());
</script>
