<script>
	import { createContext, getContext, mount } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C8 from './C8.svelte';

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
		mount((...args) => {
			run(99, () => getContext('a'));
			return C1(...args);
		}, { target: document.createElement('div') });
		mount(C2, { target: document.createElement('div'), context: new Map([[NaN, undefined]]) });
		run(99, () => getContext(0));
		mount(C8, { target: document.createElement('div'), context: new Map([['b', x[0]]]) });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
