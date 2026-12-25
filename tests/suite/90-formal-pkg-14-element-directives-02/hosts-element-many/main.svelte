<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<input use:act use:act="{x}" use:act|m = { x } {@attach att} { @attach
	(x, att) } class:x class:a = "{ x }" style:color|important="{x}" style:width={x}>
<input use:act="{x}"{@attach att}class:a={x}>
