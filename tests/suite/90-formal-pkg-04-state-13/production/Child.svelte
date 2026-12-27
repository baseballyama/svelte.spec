<script>
	import Next from './Grandchild.svelte';
	let { object } = $props();
	let next;
	export const child = () => next;
	export const refs = () => ({ object });
	export const ops = {
	11: () => {
		object.count += 1;
	},
	12: () => {
		object.inner.n = 5;
	},
	13: () => {
		object.count++;
	}
	};
</script>

<Next bind:this={next} bind:v={object} />
