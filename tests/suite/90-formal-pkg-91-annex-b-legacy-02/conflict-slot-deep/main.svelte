<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#snippet s()}a{/snippet}
{#if e}<p>{@render s()}</p>{/if}
<Child><p slot="s"><slot name="a" /></p></Child>
