<script>
	import Child from './Child.svelte';
	let x = 'p';
	function act() {}
	const att = () => {};
</script>

<svelte:element use:act
use:act="{x}"
use:act|m = { x }
{@attach att}
{ @attach
	(x, att) }
class:x
class:a = "{ x }"
style:color|important="{x}"
style:width={x} this={'p'} use:act use:act
use:act="{x}"
use:act|m = { x }
{@attach att}
{ @attach
	(x, att) }
class:bx
class:ba = "{ x }"
style:--color|important="{x}"
style:--width={x}/>
