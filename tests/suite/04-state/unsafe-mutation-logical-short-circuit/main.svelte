<script>
	// an effect gives the component a component context, so that the result does not depend on whether legacy-mode components were loaded before (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	let count = $state(0);
	let flag = $state(true);
	let d = $derived.by(() => {
		flag ||= false;
		return count;
	});
	const initial = d;
</script>

<p>{initial}</p>
