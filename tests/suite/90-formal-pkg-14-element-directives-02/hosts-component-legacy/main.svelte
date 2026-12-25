<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<Child {@attach att}/>
<Child { @attach
	((x, att)) }/>
