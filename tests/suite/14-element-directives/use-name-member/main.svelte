<script>
	const actions = {
		nested: {
			mark(node, value) {
				node.textContent = 'marked ' + value;
				console.log(this === actions.nested);
			}
		}
	};
</script>

<p use:actions.nested.mark={1}></p>
