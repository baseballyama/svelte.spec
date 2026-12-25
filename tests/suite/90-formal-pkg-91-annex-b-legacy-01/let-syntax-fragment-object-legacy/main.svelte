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

<Child><svelte:fragment slot="s" let:x={{ y, z: w }}>a</svelte:fragment></Child>
