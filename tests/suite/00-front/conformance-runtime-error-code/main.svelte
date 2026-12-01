<script>
	let count = $state(0);
	let doubled = $derived.by(() => {
		count = 1;
		return count * 2;
	});
	// gives the component a context of its own, see sec-state-declarations (unsafe mutation NOTE)
	$effect(() => {});
</script>

<p>{doubled}</p>
