<script>
	import { createContext, mount, setContext } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';

	function go() {
		reset();
		run(0, () => createContext());
		run(1, () => x[0][0]);
		run(2, () => x[0][1]);
		run(3, () => x[0][2]);
		mount(C1, { target: document.createElement('div') });
		mount((...args) => {
			run(99, () => setContext('a', 1));
			run(99, () => x[2]('wrapped'));
			return C2(...args);
		}, { target: document.createElement('div') });
		mount(C4, { target: document.createElement('div') });
		mount((...args) => {
			run(99, () => setContext('b', 2));
			return C6(...args);
		}, { target: document.createElement('div') });
		mount((...args) => {
			run(99, () => setContext('a', 2));
			return C8(...args);
		}, { target: document.createElement('div'), context: new Map([['c', 3]]) });
		mount(C10, { target: document.createElement('div'), context: new Map([]) });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
