<script>
	const a = $derived(b + 1);
	const b = $derived(await Promise.resolve(42));
</script>

<p>{a}</p>
