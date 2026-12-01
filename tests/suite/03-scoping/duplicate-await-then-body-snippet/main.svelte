<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p then a}
	{#snippet a()}x{/snippet}
{/await}
