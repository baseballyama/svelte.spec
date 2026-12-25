<script>
	import { createContext, getContext, hasContext, mount, setContext } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';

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
		}, { target: document.createElement('div'), context: new Map([[-0, 1]]) });
		run(99, () => hasContext('a'));
		mount((...args) => {
			run(99, () => setContext(x[1], undefined));
			return C2(...args);
		}, { target: document.createElement('div'), context: new Map([[x[1], x[10]]]) });
		mount(C4, { target: document.createElement('div') });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
