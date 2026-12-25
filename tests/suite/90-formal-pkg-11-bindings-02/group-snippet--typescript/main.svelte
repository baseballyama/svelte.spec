<script lang="ts">
	import Child from './Child.svelte';
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

{#snippet s(p: any)}<Child bind:group={((p as any).a)!} />{/snippet}
