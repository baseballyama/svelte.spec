<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';

	let v0 = $state({ a: { n: 1 }, b: 1 });
	let child;
	let host;
	$effect(() => { console.log([0, v0.a.n ?? 'undefined']); });

	export const start = () => { child = mount(Child, { target: host, props: { get value() { return v0; } } }); };
	export const ops = () => ({ ...child.ops, ...child.inner?.() });
	export const now = () => v0.a.n ?? 'undefined';
</script>

<div bind:this={host}></div>
