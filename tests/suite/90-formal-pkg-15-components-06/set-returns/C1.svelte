<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(3, () => setContext('b', x[0]));
	run(99, () => x[2]);
	run(99, () => setContext('a', undefined));
	run(99, () => setContext('a', null));
	run(99, () => setContext('a', NaN));
	run(99, () => setContext('a', -0));
	run(99, () => setContext('a', false));
	run(99, () => setContext('a', 1n));
	run(99, () => setContext('a', ''));
	run(99, () => setContext('a', Symbol.for('1')));
	run(99, () => getContext('b'));
	run(99, () => hasContext('b'));
	$effect(() => keep(1, getAllContexts()));
</script>
