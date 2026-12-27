<script>
	import Next from './Grandchild.svelte';
	let { object = $bindable({ count: 0, list: [1], inner: { n: 1 } }) } = $props();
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

<Next bind:this={next} bind:v={object} bind:w={object.inner} bind:x={object[key]} bind:y={object['list']} />
