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

<svelte:element this={'p'} on:foo|passive|once|preventDefault={f} />
