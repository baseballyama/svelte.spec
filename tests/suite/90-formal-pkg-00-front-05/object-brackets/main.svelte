<script>
	let items = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each items as { c = "}", d = `]${'}'}`, e = [']'] }}{c}{d}{e[0]}{/each}