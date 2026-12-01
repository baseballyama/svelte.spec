<script>
	const values = [0, -0, '', NaN, null, undefined, false, 0n, 1, '0', ' ', [], {}, -1, 1n, true, () => {}];
</script>

<output>{#each values as value}{#if value}T{:else}F{/if}{/each}</output>
