<script>
	let x = 0, y;
	$: y = x;
</script>

{#key await x}a{/key}
