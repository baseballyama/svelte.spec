<script>
	import Child from './Child.svelte';
	let c = 'p';
	let v;
	function f() {}
	function act() {}
	function trans() {
		return {};
	}
</script>

<Child let:x={{ y, z: w }}><button onclick={() => (w = 1)}>{y}{w}</button></Child>
