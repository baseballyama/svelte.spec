<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<svelte:element this={'b'} {onfoo}>a</svelte:element>
{#snippet s()}<svelte:element this={'b'} on:click>a</svelte:element>{/snippet}
