<script>
	import { onDestroy } from 'svelte';
	let { id } = $props();
	let clicks = $state(0);
	onDestroy(() => console.log(`destroy ${id}`));
</script>

<button onclick={() => clicks++}>{id}:{clicks}</button>
