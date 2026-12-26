<script>
	import Child from './Child.svelte';

	let v0 = $state({ n: 1 });
	let v1 = $state.raw({ a: v0 });
	let child;
	$effect(() => { console.log([0, v1.a.n ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v1.a.n ?? 'undefined';
</script>

<Child bind:this={child} value={v1} />
