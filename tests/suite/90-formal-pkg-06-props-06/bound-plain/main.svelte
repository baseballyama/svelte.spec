<script>
	import Child from './Child.svelte';

	let v0 = $state.raw({ a: { n: 1 }, b: 1 });
	let child;
	$effect(() => { console.log([0, v0.a.n ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.a.n ?? 'undefined';
</script>

<Child bind:this={child} bind:value={() => v0, (v) => { console.log('set'); v0 = v; }} />
