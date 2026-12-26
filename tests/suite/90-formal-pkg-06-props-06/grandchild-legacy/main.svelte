<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';

	let v0 = { a: { n: 1 }, b: 1 };
	let child;
	const show = (i, v) => { console.log([i, v]); return ''; };

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.a.n ?? 'undefined';
</script>

{show(0, v0.a.n)}
<Child bind:this={child} bind:value={() => v0, (v) => { console.log('set'); v0 = v; }} />
