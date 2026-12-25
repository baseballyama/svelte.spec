<script>
	let items = [[1, 2, 3], [4, 5, 6]];
	let n = 5;
</script>

{#each items as [, b = 1, ...[c, d = (n, 9)]], i}{b}{c}{d}{i}{/each}