<script>
	// an effect gives the component a component context, so that runes mode is known while it initializes
	$effect(() => {});

	let count = $state(0);

	function bump() {
		count++;
		return true;
	}
</script>

{#if bump()}<p>shown</p>{/if}
<p>{count}</p>
