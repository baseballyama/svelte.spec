<script>
	let count = $state(1);
	let label = $derived(`n = ${(await Promise.resolve(count)) + 1}`);
</script>

<p>{label}</p>
