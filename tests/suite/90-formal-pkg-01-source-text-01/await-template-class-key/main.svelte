<script>
	let x = 0, y;
	$: y = x;
</script>

{class { [await x] = 1 }}
