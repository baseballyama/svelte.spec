<script>
	let x = 0, y;
	$: y = x;
</script>

{#await await x then v}{v}{/await}
