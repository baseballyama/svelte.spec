<svelte:options runes={false} />
<script>
	let items = [{ a: 1, c: 2 }];
</script>

<p>{#each items as { a, b = c, c }}{a}{b}{c}{/each}</p>
