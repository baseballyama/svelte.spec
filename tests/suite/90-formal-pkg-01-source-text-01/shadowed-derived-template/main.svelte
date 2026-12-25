<script>
	let x = 0, y;
	$: y = x;
</script>

{[1].map(($derived) => $derived + 1)}
