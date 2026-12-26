<script>
	const p = Promise.resolve(1);
	const x = $derived(await p);
</script>

<p>{x}</p>
