<script>
	import { logged } from './store.js';
	const a = logged('A', 'a');
	const b = logged('B', 'b');
	let current = $state(a);
</script>

<button onclick={() => (current = b)}>switch</button>
<p>{$current}</p>
