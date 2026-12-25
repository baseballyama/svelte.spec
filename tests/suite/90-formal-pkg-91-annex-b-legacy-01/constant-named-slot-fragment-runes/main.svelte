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

<Child let:v><svelte:fragment slot="s"><button onclick={() => (v = 1)}>a</button></svelte:fragment></Child>
