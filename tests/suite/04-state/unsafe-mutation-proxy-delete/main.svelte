<script>
	// an effect gives the component a component context, so that the result does not depend on whether legacy-mode components were loaded before (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	const box = $state({ value: 0 });
	let keys = $derived.by(() => {
		delete box.value;
		return Object.keys(box).length;
	});
	const initial = keys;
</script>

<p>{initial}</p>
