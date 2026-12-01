<script>
	let items = $state([1]);
</script>

{#each items as item}
	<button onclick={() => {
		for (item of [2]);
	}}>{item}</button>
{/each}
