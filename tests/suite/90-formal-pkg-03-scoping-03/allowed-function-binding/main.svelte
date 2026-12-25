<script>
	const a = 1;
</script>

<input bind:value={() => a, () => {}} />
{#each [1] as e, n}<input bind:value={() => e, () => n} />{/each}
