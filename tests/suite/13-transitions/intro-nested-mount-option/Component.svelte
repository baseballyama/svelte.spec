<script>
	function t(node) {
		console.log('intro');
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<div in:t|global>DIV</div>
