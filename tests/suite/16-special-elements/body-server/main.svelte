<script>
	function make() {
		console.log('evaluated');
		return () => {};
	}
	function action() {}
</script>

<svelte:body onclick={make()} use:action />
<p>x</p>
