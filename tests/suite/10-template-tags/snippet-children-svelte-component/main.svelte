<script>
	import Child from './Child.svelte';
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<svelte:component this={Child}>content {n}</svelte:component>
