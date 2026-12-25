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

<Child let:v><p slot="s" let:v><button onclick={() => (v = 1)}>{v}</button></p></Child>
