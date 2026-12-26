<script>
	import { onDestroy } from 'svelte';

	let { ctx } = $props();
	const { s, c, log } = ctx;
	export const self = () => {};

	log('script', 'late', () => s.late);
	$effect.pre(() => log('pre', 'late', () => s.late));
	onDestroy(() => log('tear', 'late destroyed', () => s.late));
	$effect(() => {
		log('effect', 'late', () => s.late);
		return () => log('tear', 'late', () => s.late);
	});
</script>

{#if c.sel[1] !== null}
	<p class="b" bind:this={s.late}></p>
{/if}
