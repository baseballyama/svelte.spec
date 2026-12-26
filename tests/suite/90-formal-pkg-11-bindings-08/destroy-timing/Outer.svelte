<script>
	import { onDestroy } from 'svelte';
	import Inner from './Inner.svelte';

	let { ctx } = $props();
	const { r, c, log, call } = ctx;
	export const self = () => {};

	log('script', 'outer', () => r.outer);
	$effect.pre(() => log('pre', 'outer', () => r.outer));
	onDestroy(() => log('tear', 'outer destroyed', () => r.outer));
	$effect(() => {
		log('effect', 'outer', () => r.outer);
		return () => log('tear', 'outer', () => r.outer);
	});
</script>

<p class="b" bind:this={() => r.outerTop, (v) => { call('outer top', v); r.outerTop = v; }}></p>
{#if c.sel[3] !== null}
	<p class="b" bind:this={() => r.outer, (v) => { call('outer', v); r.outer = v; }}></p>
	<Inner {ctx}></Inner>
{/if}
