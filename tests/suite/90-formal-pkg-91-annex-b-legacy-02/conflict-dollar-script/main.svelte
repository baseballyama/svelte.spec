<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
	const has = () => $$slots.a;
</script>

{#snippet s()}a{/snippet}
{@render s()}
