<script>
	let seen;
	$: {
		var inner = 1;
		seen = inner;
	}
</script>

<p>{seen} {typeof inner}</p>
