<script>
	let x = 0, y;
	$: y = x;
</script>

{typeof { async m() { await x; } }}
