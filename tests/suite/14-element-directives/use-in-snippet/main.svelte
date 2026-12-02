<script>
	function act(node, value) {
		console.log('called', node.parentNode.nodeName, value);
	}
</script>

{#snippet item(label)}
	<span use:act={label}>{label}</span>
{/snippet}

<p>{@render item('a')}</p>
<div>{@render item('b')}</div>
