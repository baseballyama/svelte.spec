<script>
	import { createContext, getAllContexts, getContext, mount } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';

	function go() {
		reset();
		run(0, () => createContext());
		run(1, () => x[0][0]);
		run(2, () => x[0][1]);
		run(3, () => x[0][2]);
		run(4, () => createContext());
		run(5, () => x[4][0]);
		run(6, () => x[4][1]);
		run(7, () => x[4][2]);
		run(10, () => [...getAllContexts().keys()][0]);
		run(99, () => getContext(x[10]));
		run(9, () => x[10][0]);
		mount(C1, { target: document.createElement('div') });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
