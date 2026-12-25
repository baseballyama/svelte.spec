<script>
	const value = 'instance';
</script>

{#each ['inner'] as value}<input bind:value />{/each}
<i>{value}</i>
