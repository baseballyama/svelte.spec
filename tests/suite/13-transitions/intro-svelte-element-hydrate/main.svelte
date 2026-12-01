<script>
	function t(node) {
		console.log(`intro ${node.className}`);
		return {};
	}
</script>

<p class="before" in:t|global></p>
<svelte:element this={'div'}></svelte:element>
<p class="after" in:t|global></p>
