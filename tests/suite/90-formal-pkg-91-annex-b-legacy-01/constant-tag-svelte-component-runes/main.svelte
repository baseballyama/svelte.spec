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

<Child><svelte:component this={Child} slot="s" let:x v={() => (x = 1)} /></Child>
