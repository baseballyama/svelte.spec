<script>
	let x = 0, y = 0;
	$: {
		if (x) break $;
		y = x;
	}
</script>

<p>text</p>
