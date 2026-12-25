<script>
	let items = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each items as if_1}{if_1.a}{/each}{#await 1 then _2}{_2}{/await}