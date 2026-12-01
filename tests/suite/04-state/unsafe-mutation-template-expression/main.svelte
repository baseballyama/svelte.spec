<script>
	// an effect gives the component a component context, so that runes mode is known while it initializes
	$effect(() => {});

	let count = $state(0);

	function label() {
		count++;
		return 'label';
	}
</script>

<p>{label()}</p>
