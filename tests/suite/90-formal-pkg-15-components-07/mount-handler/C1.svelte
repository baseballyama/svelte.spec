<svelte:options runes={true} />

<script>
	import { getAllContexts, mount, setContext } from 'svelte';
	import { handlers, run } from './run.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';

	run(1, () => setContext('b', 1));
	handlers[0] = () => {
		mount(C2, { target: document.createElement('div') });
		run(8, () => getAllContexts());
		mount(C6, { target: document.createElement('div'), context: new Map([['z', 9]]) });
	};
</script>
