<script>
	let items = [{ name: 'a', other: 'b' }];
</script>

{#each items as { name, ...rest }}<input bind:value={rest.other} />{/each}
