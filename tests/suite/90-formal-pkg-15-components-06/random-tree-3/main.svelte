<script>
	import { createContext, getAllContexts, hasContext, setContext } from 'svelte';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';

	reset();
	run(0, () => createContext());
	run(1, () => x[0][0]);
	run(2, () => x[0][1]);
	run(3, () => x[0][2]);
	run(4, () => createContext());
	run(5, () => x[4][0]);
	run(6, () => x[4][1]);
	run(7, () => x[4][2]);
	run(99, () => getAllContexts());
	run(99, () => hasContext(0));
	run(99, () => setContext('a', 2));
</script>

<C1 />
<C8 />
