<script>
	let count = $state(0);
	outer: for (const n of [1, 2]) {
		if (n === 2) break outer;
		count += n;
	}
</script>

<p>{count}</p>
