<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label for="i">x</label>
<label for="">x</label>
<label for>x</label>
<label for={x}>x</label>
<label {...rest}>x</label>
<legend>x</legend>
<svelte:element this={'label'}>x</svelte:element>
<my-label>x</my-label>
