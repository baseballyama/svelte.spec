<script>
	const items = [{ a: 1 }, { a: 3, b: 4 }];
</script>

<p>{#each items as { a, b = a + 1, c = [b] }}[{a},{b},{c}]{/each}</p>
