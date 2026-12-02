<script>
	function t(node, { duration }) {
		return { duration, css: (t) => `opacity: ${t}` };
	}

	// not read before the outro
	let duration = $derived(10);
</script>

<div in:t={{ duration: 10 }} out:t={{ duration }}>hello</div>
