<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p}
	w
{:catch e}
	{#snippet e()}x{/snippet}
	{@render e()}
{/await}
