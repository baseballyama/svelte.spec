<script>
	let count = $state(0);
	function readAndWrite() {
		count = 1;
		return 'text';
	}
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<p>{readAndWrite()}</p>
