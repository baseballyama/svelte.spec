<svelte:options customRenderer="./a.js" />
<script>
	let { message } = $props();
	throw new Error(message);
</script>
