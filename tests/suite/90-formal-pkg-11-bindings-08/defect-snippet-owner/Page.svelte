<script>
	import { onDestroy } from 'svelte';
	import Wrapper from './Wrapper.svelte';

	let { ctx } = $props();
	const { s, c, log } = ctx;
	export const self = () => {};

	log('script', 'page', () => s.el);
	$effect.pre(() => log('pre', 'page', () => s.el));
	onDestroy(() => log('tear', 'page destroyed', () => s.el));
	$effect(() => {
		log('effect', 'page', () => s.el);
		return () => log('tear', 'page', () => s.el);
	});
</script>

{#if c.sel[1] !== null}
	<Wrapper {ctx}>
		<p class="b" bind:this={s.el}></p>
	</Wrapper>
{/if}
