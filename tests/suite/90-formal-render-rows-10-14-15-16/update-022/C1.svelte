<script>
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	let { sn0_0, sn0_1 } = $props();
	$effect.pre(() => {
		console.log('init 0 0');
	});
</script>

<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
{#if st.s2 === 0}<C8 />{/if}
