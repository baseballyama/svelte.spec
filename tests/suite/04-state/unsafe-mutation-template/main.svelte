<script>
	// an effect gives the component a component context, so that the result does not depend on whether legacy-mode components were loaded before (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	let count = $state(0);

	function bump() {
		count++;
		return true;
	}
</script>

{#if bump()}<p>shown</p>{/if}
<p>{count}</p>
