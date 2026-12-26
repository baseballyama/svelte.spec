<script>
	import { onDestroy } from 'svelte';

	let { ctx } = $props();
	const { r, log } = ctx;
	export const self = () => {};

	onDestroy(() => log('tear', 'sees main', () => r.main));
	onDestroy(() => log('tear', 'sees mainInner', () => r.mainInner));
	onDestroy(() => log('tear', 'sees outerTop', () => r.outerTop));
	onDestroy(() => log('tear', 'sees outer', () => r.outer));
	onDestroy(() => log('tear', 'sees inner', () => r.inner));
</script>

