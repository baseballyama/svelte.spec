<script>
	let x = 0, y;
	$: y = x;
</script>

<p title="a{$state.snapshot(x)}"></p>
