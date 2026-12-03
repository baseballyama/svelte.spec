<script>
	const refs = ['1', '2', '3'];
	$: console.log(refs.join(','));
</script>

{#each refs as ref}
	<input bind:value={ref} />
{/each}
