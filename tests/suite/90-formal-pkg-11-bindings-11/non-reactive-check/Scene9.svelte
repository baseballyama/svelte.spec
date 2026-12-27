<script>
	const l = [{ a: 'x' }];
</script>

{#each l as item}
	<input bind:value={item.a} />
{/each}
