<script>
	import { onMount } from 'svelte';
	let count = $state(0);
	onMount(() => console.log('mount', count));
</script>

<button onclick={() => count++}>{count}</button>
