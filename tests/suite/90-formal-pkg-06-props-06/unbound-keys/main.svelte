<script>
	import Child from './Child.svelte';

	let v0 = $state({ o: { n: 1 }, list: [1, 2] });
	let child;
	$effect(() => { console.log([0, v0.list[1] ?? 'undefined']); });
	$effect(() => { console.log([2, Object.keys(v0.o).join()]); });
	$effect(() => { console.log([3, Object.keys(v0.list).join()]); });
	$effect(() => { console.log([4, v0.list.length ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.list[1] ?? 'undefined';
</script>

<Child bind:this={child} value={v0} />
