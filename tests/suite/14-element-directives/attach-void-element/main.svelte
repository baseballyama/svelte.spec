<script>
	function attachment(node) {
		node.value = 'set from attachment';
	}
</script>

<input {@attach attachment}>
<svelte:element this={'input'} {@attach attachment} />
