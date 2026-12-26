<svelte:options customRenderer="./a.js" />
<script>
	let { s } = $props();
</script>
<l>{s}</l>
