<script module>
	import { logged } from './store.js';
	let current = logged('A', 'a');
</script>

<script>
	const next = logged('B', 'b');
	function sw() {
		current = next;
	}
</script>

<button on:click={sw}>switch</button>
<p>{$current}</p>
