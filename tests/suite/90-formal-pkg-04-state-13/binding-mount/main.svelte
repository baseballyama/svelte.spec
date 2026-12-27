<script>
	import { mount } from 'svelte';
	import Next from './Child.svelte';
	let object = $state({ count: 0, list: [1], inner: { n: 1 } });
	let next;
	let host;
	export const start = () => { next = mount(Next, { target: host, props: { get object() { return object; } } }); };
	export const child = () => next;
	export const refs = () => ({ object });
	export const ops = {};
</script>

<div bind:this={host}></div>
