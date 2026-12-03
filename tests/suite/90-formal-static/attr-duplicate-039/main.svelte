<script>
	import Child from './Child.svelte';
	let v = $state('');
	let rest = {};
	function f() {}
</script>

<svelte:element this="div" value="1" bind:value={v}></svelte:element>
