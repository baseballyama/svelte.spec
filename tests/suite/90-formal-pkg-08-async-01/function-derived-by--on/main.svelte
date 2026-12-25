<script>
	const p = Promise.resolve(1);
	const x = $derived.by(async () => await p);
</script>

<p>{typeof x}</p>
