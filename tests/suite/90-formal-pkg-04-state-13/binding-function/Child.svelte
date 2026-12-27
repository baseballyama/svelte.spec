<script>
	import Next from './Grandchild.svelte';
	let { object } = $props();
	const key = 'count';
	let next;
	export const child = () => next;
	export const refs = () => ({ object, key });
	export const ops = {
	3: () => {
		object.count += 1;
	}
	};
</script>

<Next bind:this={next} bind:v={() => object, (v) => { object = v; }} bind:w={() => object.inner, (v) => { object.inner = v; }} bind:x={() => object.count, (v) => { object.count = v; }} bind:y={() => object.list, (v) => { object.list = v; }} />
