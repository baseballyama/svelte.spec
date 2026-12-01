<script>
	// an effect gives the component a component context, so that the result does not depend on whether legacy-mode components were loaded before (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	let count = $state(0);
	const box = $state({ value: 0 });
	let doubled = $derived.by(() => {
		box.value = count;
		return count * 2;
	});
	const initial = doubled;
</script>

<p>{initial}</p>
