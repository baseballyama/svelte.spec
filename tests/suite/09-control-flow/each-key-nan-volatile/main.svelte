<script>
	const items = [{ k: NaN }, { k: 1 }];
</script>

<output>{#each items as item (item.k)}<span>{item.k}</span>{/each}</output>
