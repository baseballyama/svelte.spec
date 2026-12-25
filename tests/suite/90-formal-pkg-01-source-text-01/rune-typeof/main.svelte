<script>
	let x = 0, y;
	$: y = x;
</script>

{$effect.tracking() ? 1 : 2}
