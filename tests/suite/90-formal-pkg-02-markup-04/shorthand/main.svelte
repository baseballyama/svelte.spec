<script>
	import Child from './Child.svelte';
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<p {x}{ y } {
	yes
}></p><p x={x} y={y} yes={yes}></p><Child {x} { y }/><Child x={x} y={y}/>
