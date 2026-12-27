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

<!-- svelte-ignore ownership_invalid_mutation -->
<Next bind:this={next} bind:v={object} bind:w={object.inner} bind:x={object[key]} bind:y={object['list']} />
