<script>
	import C from './C.svelte';
	function f() {}
	let items = $state([1]);
</script>

{#each items as item (item)}
	<C animate:f />
{/each}
