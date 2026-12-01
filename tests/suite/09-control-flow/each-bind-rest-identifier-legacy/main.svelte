<script>
	let objects = [{ a: 'x', b: 'y' }];
	let arrays = [['a', 'b']];
</script>

{#each objects as { a, ...rest }}<input bind:value={rest} />{/each}
{#each arrays as [first, ...[third]]}<input bind:value={third} />{/each}
