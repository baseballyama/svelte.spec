<script>
	const p = Promise.resolve(1);
	const x = $derived.by(async () => {
		if (p) await p;
		return 1;
	});
</script>

<p>{typeof x}</p>
