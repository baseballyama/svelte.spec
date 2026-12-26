<svelte:options customRenderer="./embed.js" />
<script>
	let { a } = $props();
</script>
<p>{a}</p>
