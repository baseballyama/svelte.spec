<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext(0));
	run(99, () => hasContext(0));
	run(99, () => getContext(NaN));
	run(99, () => hasContext(NaN));
	run(99, () => getContext('1'));
	run(99, () => hasContext('1'));
	run(99, () => getContext(Symbol.for('1')));
	run(99, () => hasContext(Symbol.for('1')));
	run(99, () => getContext(Symbol.for('2')));
	run(99, () => hasContext(Symbol.for('2')));
	run(99, () => getContext(x[0]));
	run(99, () => hasContext(x[0]));
	run(99, () => getContext(false));
	run(99, () => hasContext(false));
	run(99, () => setContext(0, NaN));
	run(99, () => setContext('', -0));
	run(99, () => getAllContexts());
</script>
