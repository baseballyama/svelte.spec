<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let Current = $state(A);
	function attachment(node) {
		console.log('attach', node.nodeName);
		return () => console.log('cleanup', node.nodeName);
	}
	function sc(node) {
		console.log('svelte:component', node.nodeName);
		return () => console.log('svelte:component cleanup', node.nodeName);
	}
</script>

<button onclick={() => (Current = Current === A ? B : A)}>swap</button>
<Current {@attach attachment} />
<svelte:component this={Current} {@attach sc} />
