<script>
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	let { sn2_0, sn2_1, sn2_2 } = $props();
	console.log('init 0 0');
</script>

<i id="m0"></i>
{#if st.s0 === 0}<C2 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
