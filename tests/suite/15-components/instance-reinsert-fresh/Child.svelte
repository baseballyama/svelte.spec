<script>
	import { onMount } from 'svelte';
	let count = $state(0);
	onMount(() => {
		console.log('mount');
		return () => console.log('destroy');
	});
</script>

<button onclick={() => count++}>{count}</button>
