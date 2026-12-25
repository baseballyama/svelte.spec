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

<Child><Child slot="s" let:x><p slot="s"><button onclick={() => (x = 1)}>{x}</button></p></Child></Child>
