<script>
	import Next from './Child.svelte';
	let p = $state({ n: 1, deep: { n: 2 } });
	let object = $state.raw({ inner: p });
	let next;
	export const child = () => next;
	export const refs = () => ({ p, object });
	export const ops = {};
</script>

<Next bind:this={next} object={object} />
