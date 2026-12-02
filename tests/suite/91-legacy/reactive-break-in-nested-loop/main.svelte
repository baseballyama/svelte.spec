<script>
	let n = 0;
	let log = [];
	$: {
		const seen = [];
		for (const x of [1, 2, 3]) {
			if (x === 2) break;
			seen.push(x);
		}
		if (n > 0) break $;
		log = seen;
	}
</script>

<button on:click={() => n++}>inc</button>
<p>{log.join(',')}</p>
