<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

<svelte:element this={'div'} style="color: red" style:color={a}></svelte:element>
