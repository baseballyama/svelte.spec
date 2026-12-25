<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

<svelte:element this={'div'} class:act="{a}{b}"></svelte:element>
