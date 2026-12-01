<script>
	const items = [{ a: 1 }, { a: 2 }];
</script>

{#each items as item ([item.a])}<span>{item.a}</span>{/each}
