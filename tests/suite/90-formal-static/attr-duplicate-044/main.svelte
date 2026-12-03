<script>
	import Child from './Child.svelte';
	let v = $state('');
	let rest = {};
	function f() {}
</script>

<svelte:element this="div" bind:value={v} bind:value={v}></svelte:element>
