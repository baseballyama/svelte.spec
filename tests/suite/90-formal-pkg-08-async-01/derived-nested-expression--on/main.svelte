<script>
	const p = Promise.resolve(1);
	const x = $derived([1, (await p) + 1].length);
</script>

<p>x</p>
