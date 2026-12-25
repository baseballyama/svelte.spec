<script>
	import { createContext, setContext } from 'svelte';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';

	reset();
	run(0, () => ({}));
	run(1, () => ({}));
	run(3, () => createContext());
	run(4, () => x[3][0]);
	run(5, () => x[3][1]);
	run(6, () => x[3][2]);
	run(99, () => setContext(undefined, 100));
	run(99, () => setContext(null, 101));
	run(99, () => setContext(true, 102));
	run(99, () => setContext(NaN, 103));
	run(99, () => setContext(0, 104));
	run(99, () => setContext(1, 105));
	run(99, () => setContext(0.5, 106));
	run(99, () => setContext(Infinity, 107));
	run(99, () => setContext(-Infinity, 108));
	run(99, () => setContext(1n, 109));
	run(99, () => setContext(0n, 110));
	run(99, () => setContext('', 111));
	run(99, () => setContext('1', 112));
	run(99, () => setContext('NaN', 113));
	run(99, () => setContext('undefined', 114));
	run(99, () => setContext('a', 115));
	run(99, () => setContext('😀', 116));
	run(99, () => setContext(Symbol.for('1'), 117));
	run(99, () => setContext(Symbol.for('2'), 118));
	run(99, () => setContext(x[0], 119));
	run(99, () => setContext(x[1], 120));
	run(99, () => setContext(x[4], 121));
</script>

<C1 />
