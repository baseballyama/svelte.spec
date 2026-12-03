<script>
	const value = $state({ a: { b: { c: 0 } } });
	$effect(() => {
		value.a.b.c += 1;
	});
</script>
