<script>
	const items = [{ a: 1, b: 5, c: 2 }];
</script>

<p>{#each items as { a, b = c, c }}{a}{b}{c}{/each}</p>
