<script>
	import { setContext } from 'svelte';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	reset();
	run(0, () => ({}));
	run(99, () => setContext(-0, 0));
	run(99, () => setContext(NaN, 1));
	run(99, () => setContext(1, 2));
	run(99, () => setContext('1', 3));
	run(99, () => setContext(undefined, 4));
	run(99, () => setContext(null, 5));
	run(99, () => setContext(Symbol.for('1'), 6));
	run(99, () => setContext(x[0], 7));
	run(99, () => setContext(1n, 8));
</script>

<C1 />
<C2 />
