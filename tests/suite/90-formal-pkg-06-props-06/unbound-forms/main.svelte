<script>
	import Child from './Child.svelte';

	let v0 = $state({ a: { n: 1 }, b: 1 });
	let child;
	$effect(() => { console.log([0, v0.a.n ?? 'undefined']); });
	$effect(() => { console.log([2, v0.a.m ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.a.n ?? 'undefined';
</script>

<Child bind:this={child} value={v0} />
