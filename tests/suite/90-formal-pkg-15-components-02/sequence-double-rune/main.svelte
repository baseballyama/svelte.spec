<script>
	import Child from './Child.svelte';
	let { a, b, c, v, r, rest } = {};
	let s = $state(0);
	function f() {
		return act;
	}
	function act() {}
	function trans() {
		return {};
	}
</script>

<Child x="{a, b}" />
