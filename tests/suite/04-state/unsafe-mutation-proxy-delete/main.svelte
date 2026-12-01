<script>
	// an effect gives the component a component context, so that runes mode is known while it initializes
	$effect(() => {});

	const box = $state({ value: 0 });
	let keys = $derived.by(() => {
		delete box.value;
		return Object.keys(box).length;
	});
	const initial = keys;
</script>

<p>{initial}</p>
