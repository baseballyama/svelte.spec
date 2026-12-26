<script>
	import { onDestroy } from 'svelte';

	let { ctx } = $props();
	const { s, log } = ctx;
	export const self = () => {};

	log('script', 'child', () => s.child);
	log('script', 'parent place', () => s.el);
	$effect.pre(() => log('pre', 'child', () => s.child));
	onDestroy(() => log('tear', 'child destroyed', () => s.child));
	$effect(() => {
		log('effect', 'child', () => s.child);
		return () => log('tear', 'child', () => s.child);
	});
</script>

<p class="b" bind:this={s.child}></p>
