<script>
	let { x, y } = $props();

	export function reset() {
		x = 0;
	}
	export const reads = () => [x, x, y, y];
</script>
