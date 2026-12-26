<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	const w0 = writable({ a: { n: 1 }, b: 1 });
	const s0 = { subscribe: w0.subscribe, set: (v) => { console.log('set'); w0.set(v); } };
	let child;
	$effect(() => { console.log([0, $s0.a.n ?? 'undefined']); });

	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => $s0.a.n ?? 'undefined';
</script>

<Child bind:this={child} bind:value={$s0} />
