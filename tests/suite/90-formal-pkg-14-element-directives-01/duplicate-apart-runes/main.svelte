<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

<div style:color={a} class:color style:top={b} style:color="red"></div>
