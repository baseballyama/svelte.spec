<script>
	let x = 0, y = 0;
	outer: for (const i of [1, 2]) {
		for (const j of [1, 2]) {
			if (i === j) continue outer;
			y = j;
		}
	}
</script>

<p>text</p>
