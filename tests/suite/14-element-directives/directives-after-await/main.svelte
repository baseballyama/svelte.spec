<script>
	import Child from './Child.svelte';

	// a macrotask, so that the directives cannot run before the instance script resumes by accident
	await new Promise((r) => setTimeout(r));

	let value = $state('ready');

	function run(node, v) {
		console.log('action', node.nodeName, v, node.isConnected);
	}
	function att(v) {
		return (node) => console.log('attach', node.nodeName, v, node.isConnected);
	}
</script>

<div use:run={value}></div>
<p {@attach att(value)}></p>
<Child {@attach att('child-' + value)} />
