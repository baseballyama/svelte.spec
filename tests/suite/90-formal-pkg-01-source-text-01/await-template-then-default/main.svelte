<script>
	let x = 0, y;
	$: y = x;
</script>

{#await {} then { a = await x }}{a}{/await}
