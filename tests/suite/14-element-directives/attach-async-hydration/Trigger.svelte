<script>
	export function action(node) {
		console.log('attached', node.textContent.trim());
		return () => console.log('cleanup');
	}
</script>
