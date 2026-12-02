<script>
	function t(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<p transition:t>foo</p>
