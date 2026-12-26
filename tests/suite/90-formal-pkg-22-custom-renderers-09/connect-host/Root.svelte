<svelte:options customRenderer="./host.js" />
<script>
	let { a } = $props();
</script>
<p>{a}</p>
