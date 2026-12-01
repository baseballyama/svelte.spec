<script>
	function focus(node) {
		node.focus();
	}
</script>

<input {...{}} onfocus={() => console.log('spread onfocus')} use:focus />
<svelte:element this={'input'} onfocus={() => console.log('svelte:element onfocus')} use:focus />
