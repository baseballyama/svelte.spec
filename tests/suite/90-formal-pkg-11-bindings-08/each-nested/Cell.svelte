<script>
	import { onDestroy } from 'svelte';

	let { ctx, children } = $props();
	const { r, log } = ctx;
	export const self = () => {};

	onDestroy(() => log('tear', 'cell 0', () => r.cell[0]));
</script>

{@render children?.()}
