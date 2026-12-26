<script>
	import { onDestroy } from 'svelte';

	let { ctx } = $props();
	const { r, c, log, call } = ctx;
	export const self = () => {};

	log('script', 'inner', () => r.inner);
	$effect.pre(() => log('pre', 'inner', () => r.inner));
	onDestroy(() => log('tear', 'inner destroyed', () => r.inner));
	$effect(() => {
		log('effect', 'inner', () => r.inner);
		return () => log('tear', 'inner', () => r.inner);
	});
</script>

{#if c.sel[4] !== null}
	{#if c.sel[5] !== null}
		<p class="b" bind:this={() => r.inner, (v) => { call('inner', v); r.inner = v; }}></p>
	{/if}
{/if}
