<script>
	const fn = (node, value) => {
		node.textContent = 'applied ' + (value ?? '');
	};
	let a = { b: { 'c-d': fn } };
	let directive = $derived(a);
</script>

<div use:directive.b.c-d></div>
<div use:directive.b.c-d={1}></div>
