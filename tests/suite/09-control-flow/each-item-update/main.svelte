<script>
	let items = $state([1]);
</script>

{#each items as item}
	<button onclick={() => item++}>{item}</button>
{/each}
