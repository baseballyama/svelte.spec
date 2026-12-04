<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

{#snippet sn0_0()}<C3 />{/snippet}
{#snippet sn0_1()}<C4 />{/snippet}
{#snippet sn0_2()}<C5 />{/snippet}
<i id="m0.0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
