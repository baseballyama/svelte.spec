<script>
	let x = 0, y;
	$: y = x;
</script>

{#await 1 catch e}{await e}{/await}
