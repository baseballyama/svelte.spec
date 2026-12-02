<script>
	function fade(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<p out:fade>A</p>
