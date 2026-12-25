<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

{#if v}{@const { a: c } = k}<Child bind:c />{/if}
