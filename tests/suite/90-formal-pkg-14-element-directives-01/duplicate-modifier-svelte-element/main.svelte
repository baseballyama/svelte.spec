<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

<svelte:element this={'div'} style:color={a} style:color|important={a}></svelte:element>
