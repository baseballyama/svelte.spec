<svelte:options customRenderer="./a.js" />
<script>
	let { a } = $props();
</script>
<p>{a}</p>
