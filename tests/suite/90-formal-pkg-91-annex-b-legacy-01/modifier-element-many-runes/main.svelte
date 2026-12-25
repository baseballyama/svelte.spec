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

<p on:foo|preventDefault|stopPropagation|stopImmediatePropagation|capture|once|nonpassive|self|trusted={f}>a</p>
