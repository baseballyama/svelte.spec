<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let label = 'a';
	function att(l) {
		return (node) => {
			console.log('attach', l, node.nodeName);
			return () => console.log('cleanup', l);
		};
	}
</script>

<button on:click={() => (label = 'b')}>change</button>
<Child {@attach att(label)} />
