<svelte:options customRenderer="./e.js" />
<script>
	let { message } = $props();
	throw new Error(message);
</script>
