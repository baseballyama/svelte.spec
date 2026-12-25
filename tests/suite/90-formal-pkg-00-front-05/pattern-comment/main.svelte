<script>
	let items = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each items as { /* x, */ a // , y
, /**/ b /* = 1 */ }}{a}{b}{/each}