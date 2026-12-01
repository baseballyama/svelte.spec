<script>
	let { stores } = $props();
</script>

{#each stores as s}
	<p>{$s}</p>
{/each}
