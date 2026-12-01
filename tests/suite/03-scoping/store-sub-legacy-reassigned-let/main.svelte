<script>
	import { logged } from './store.js';
	let current = logged('A', 'a');
	const next = logged('B', 'b');
</script>

<button on:click={() => (current = next)}>switch</button>
<p>{$current}</p>
