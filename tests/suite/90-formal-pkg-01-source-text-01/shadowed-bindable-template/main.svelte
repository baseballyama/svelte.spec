<script>
	let x = 0, y;
	$: y = x;
</script>

{[1].map(($bindable) => $bindable + 1)}
