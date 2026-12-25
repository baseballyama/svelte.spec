<script>
	import { getAllContexts, mount, setContext } from 'svelte';
	import { keep, run } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';

	run(99, () => setContext('b', 1));
	mount((...args) => {
		run(99, () => setContext('a', 2));
		run(99, () => setContext('c', 2));
		return C2(...args);
	}, { target: document.createElement('div') });
	run(99, () => getAllContexts());
	mount(C4, { target: document.createElement('div') });
	mount((...args) => {
		run(99, () => setContext('b', 3));
		return C5(...args);
	}, { target: document.createElement('div'), context: new Map([['z', 3]]) });
	run(99, () => getAllContexts());
	$effect(() => keep(1, getAllContexts()));
</script>

<C7 />
