<script>
	// an effect gives the component a component context, so that the result does not depend on whether legacy-mode components were loaded before (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	let n = $state(1);
	let one = $derived(n);
	let d = $derived.by(() => {
		one ||= 2;
		return 0;
	});
	const initial = d;
</script>

<p>{initial}</p>
