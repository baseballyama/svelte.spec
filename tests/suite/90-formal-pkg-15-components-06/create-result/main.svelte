<script>
	import { createContext, getContext, hasContext } from 'svelte';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';

	reset();
	run(0, () => createContext());
	run(1, () => x[0][0]);
	run(2, () => x[0][1]);
	run(3, () => x[0][2]);
	run(4, () => createContext());
	run(5, () => x[4][0]);
	run(6, () => x[4][1]);
	run(7, () => x[4][2]);
	run(99, () => x[0][3]);
	run(99, () => getContext(x[0]));
	run(99, () => hasContext(x[0]));
	run(99, () => getContext(x[1]));
	run(99, () => hasContext(x[1]));
	run(99, () => getContext(x[2]));
	run(99, () => hasContext(x[2]));
	run(99, () => getContext(x[3]));
	run(99, () => hasContext(x[3]));
	run(99, () => x[6]('other'));
</script>

<C1 />
