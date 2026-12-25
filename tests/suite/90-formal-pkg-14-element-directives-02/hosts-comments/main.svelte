<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<p /* a */ use:act /* c */ // d
use:act="{x}" /* c */ // d
use:act|m = { x } /* c */ // d
{@attach att} /* c */ // d
{ @attach
	(x, att) } /* c */ // d
class:x /* c */ // d
class:a = "{ x }" /* c */ // d
style:color|important="{x}" /* c */ // d
style:width={x} // b
></p>
