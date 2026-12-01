<script>
	import Child from './Child.svelte';
	let tag = $state('div');
	const log = (label) => (node) => console.log(label, node.isConnected, node.querySelectorAll('span, b').length);
	const act = (node, label) => console.log(label, node.isConnected, node.querySelectorAll('span, b').length);
	$effect(() => console.log('top effect'));
</script>

<button onclick={() => (tag = 'section')}>tag</button>
<svelte:element this={tag} {@attach log('outer attach')} use:act={'outer action'}>
	<span {@attach log('inner attach')} use:act={'inner action'}>x</span>
	<Child />
</svelte:element>
<p {@attach log('sibling')}></p>
