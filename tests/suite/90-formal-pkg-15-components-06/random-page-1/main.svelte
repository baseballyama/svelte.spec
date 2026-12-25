<script>
	import { createContext, getAllContexts, hasContext, mount } from 'svelte';
	import { reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';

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
		run(99, () => x[1]());
		mount((...args) => {
			run(99, () => x[3]());
			run(99, () => getAllContexts());
			return C1(...args);
		}, { target: document.createElement('div'), context: new Map([[x[1], 1]]) });
		mount((...args) => {
			run(99, () => x[6](2));
			return C5(...args);
		}, { target: document.createElement('div') });
		run(99, () => hasContext(x[1]));
	}
</script>

<button onclick={go}>go</button>
