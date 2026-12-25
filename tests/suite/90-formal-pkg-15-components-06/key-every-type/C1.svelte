<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext(undefined));
	run(99, () => getContext(null));
	run(99, () => getContext(true));
	run(99, () => getContext(NaN));
	run(99, () => getContext(0));
	run(99, () => getContext(1));
	run(99, () => getContext(0.5));
	run(99, () => getContext(Infinity));
	run(99, () => getContext(-Infinity));
	run(99, () => getContext(1n));
	run(99, () => getContext(0n));
	run(99, () => getContext(''));
	run(99, () => getContext('1'));
	run(99, () => getContext('NaN'));
	run(99, () => getContext('undefined'));
	run(99, () => getContext('a'));
	run(99, () => getContext('😀'));
	run(99, () => getContext(Symbol.for('1')));
	run(99, () => getContext(Symbol.for('2')));
	run(99, () => getContext(x[0]));
	run(99, () => getContext(x[1]));
	run(99, () => getContext(x[4]));
	run(2, () => ({}));
	run(99, () => getContext(x[2]));
	run(99, () => hasContext(x[2]));
	run(99, () => getContext(false));
	run(99, () => hasContext(false));
	run(99, () => getContext(2));
	run(99, () => hasContext(2));
	run(99, () => getContext('A'));
	run(99, () => hasContext('A'));
	run(99, () => getContext('0'));
	run(99, () => hasContext('0'));
	run(99, () => getAllContexts());
</script>
