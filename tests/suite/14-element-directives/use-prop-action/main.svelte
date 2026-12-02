<script>
	import Child from './Child.svelte';
	let value = $state('foo');
	function act(node, v) {
		console.log('called', node.nodeName, v);
		return { update: (v) => console.log('update', v) };
	}
</script>

<button onclick={() => (value = 'bar')}>change</button>
<Child action={act} {value} />
