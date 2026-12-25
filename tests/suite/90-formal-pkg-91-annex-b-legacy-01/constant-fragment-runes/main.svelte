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

<Child><svelte:fragment slot="s" let:x><button onclick={() => (x = 1)}>{x}</button></svelte:fragment></Child>
