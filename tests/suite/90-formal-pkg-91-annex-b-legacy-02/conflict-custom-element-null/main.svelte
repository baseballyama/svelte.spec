<svelte:options customElement={null} />

<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#snippet s()}a{/snippet}
{@render s()}
<slot />
