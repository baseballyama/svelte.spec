<script>
	let items = [[1, 2, 3], [4, 5, 6]];
	let n = 5;
</script>

{#await items then [n[0]]}{/await}