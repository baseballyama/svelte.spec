<script>
	const missing = undefined;
	const present = { mark: (node) => (node.textContent = 'marked') };
</script>

<p use:missing?.mark></p>
<p use:present?.mark></p>
