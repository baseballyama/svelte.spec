<script>
	import { onMount, onDestroy } from 'svelte';
	let el;
	let node;
	onMount(() => {
		node = el;
		console.log(`mount ${node.isConnected}`);
		return () => console.log(`cleanup ${node.isConnected}`);
	});
	onDestroy(() => console.log(`destroy ${node?.isConnected}`));
</script>

<p bind:this={el}>child</p>
