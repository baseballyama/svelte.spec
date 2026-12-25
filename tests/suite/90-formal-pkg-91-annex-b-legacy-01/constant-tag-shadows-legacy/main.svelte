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

<Child><button slot="s" let:v onclick={() => (v = 1)}>a</button></Child>
