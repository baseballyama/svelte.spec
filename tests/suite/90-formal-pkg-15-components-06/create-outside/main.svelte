<script>
	import { createContext, mount } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	function go() {
		reset();
		run(0, () => createContext());
		run(1, () => x[0][0]);
		run(2, () => x[0][1]);
		run(3, () => x[0][2]);
		run(99, () => x[1]());
		run(99, () => x[2](1));
		run(99, () => x[3]());
		mount(C1, { target: document.createElement('div') });
		run(99, () => x[1]());
		run(99, () => x[3]());
		mount(C2, { target: document.createElement('div') });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
