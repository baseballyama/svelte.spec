<script>
	import { mount, setContext } from 'svelte';
	import { report, reset, run, x } from './run.js';
	import C1 from './C1.svelte';

	function go() {
		reset();
		run(0, () => ({}));
		run(1, () => setContext('a', x[0]));
		mount((...args) => {
			run(2, () => setContext('a', x[0]));
			return C1(...args);
		}, { target: document.createElement('div') });
		run(3, () => setContext('b', 1));
		run(99, () => x[3]);
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
