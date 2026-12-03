<script>
	import { counter, read } from './shared.svelte.js';

	// module state is shared between the modes of the test
	counter.n = 0;

	function onclick() {
		try {
			console.log('value', read());
		} catch (e) {
			console.log('caught ' + e.message);
		}
	}
</script>

<button {onclick}>read</button>
<button onclick={() => counter.n++}>inc</button>
