<script>
	import { createContext, getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C7 from './C7.svelte';

	reset();
	run(0, () => createContext());
	run(1, () => x[0][0]);
	run(2, () => x[0][1]);
	run(3, () => x[0][2]);
	run(99, () => setContext('a', 1));
	run(99, () => x[2](1));
	render(C1).body;
	run(99, () => getAllContexts());
	render(C3, { context: new Map([['c', 3], ['a', undefined], ['c', 2]]) }).body;
	run(99, () => getContext('b'));
	run(99, () => hasContext('b'));
</script>

<C7 />
