<script module>
	let count = $state(1);
	const add = () => (count += 10);
</script>

<script>
	import { state } from './stores.js';
	const text = $state(2);
</script>

<button onclick={add}>{count}, {text}, {$state(3)}</button>
