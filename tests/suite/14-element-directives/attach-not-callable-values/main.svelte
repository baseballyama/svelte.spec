<script>
	function onerror(error) {
		console.log(error instanceof TypeError);
	}
</script>

{#each [1, 'x', true, -1n] as value}
	<svelte:boundary {onerror}>
		<div {@attach value}></div>
		{#snippet failed()}
			<p>failed</p>
		{/snippet}
	</svelte:boundary>
{/each}
