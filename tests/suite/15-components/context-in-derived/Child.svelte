<script>
	import { getContext } from 'svelte';
	let count = $state(0);
	let total = $derived(multiply(count));

	function multiply(num) {
		return num * getContext('factor');
	}
</script>

<button onclick={() => count++}>{total}</button>
