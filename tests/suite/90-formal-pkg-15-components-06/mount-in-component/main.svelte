<script>
	import { mount, setContext } from 'svelte';
	import { report, reset, run } from './run.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';

	function go() {
		reset();
		mount((...args) => {
			run(99, () => setContext('a', 1));
			return C1(...args);
		}, { target: document.createElement('div') });
		mount(C8, { target: document.createElement('div') });
	}
</script>

<button onclick={go}>go</button>
<button onclick={report}>report</button>
