<script>
	let items = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each items as { a, b: { length = n }, ...rest }}{a}{length}{rest.a}{/each}