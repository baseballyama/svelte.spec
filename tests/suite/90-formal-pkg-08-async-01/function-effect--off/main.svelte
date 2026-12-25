<script>
	const p = Promise.resolve(1);
	$effect(() => {
		(async () => await p)();
	});
</script>

<p>x</p>
