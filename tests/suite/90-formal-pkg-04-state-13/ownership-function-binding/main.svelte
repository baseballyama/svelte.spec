<script>
	import Next from './Child.svelte';
	let object = $state({ count: 0, list: [1], inner: { n: 1 } });
	let next;
	export const child = () => next;
	export const refs = () => ({ object });
	export const ops = {};
</script>

<Next bind:this={next} bind:object={() => object, (v) => { object = v; }} />
