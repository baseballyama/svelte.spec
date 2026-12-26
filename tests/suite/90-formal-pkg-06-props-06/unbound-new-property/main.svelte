<script>
	import Child from './Child.svelte';

	let v0 = $state({ a: { b: { c: 1 } } });
	let child;
	$effect(() => { console.log([0, v0.a.b.m ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.a.b.m ?? 'undefined';
</script>

<Child bind:this={child} value={v0} />
