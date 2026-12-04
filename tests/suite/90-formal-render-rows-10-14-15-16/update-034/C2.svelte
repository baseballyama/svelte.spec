<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C7 from './C7.svelte';
</script>

{#snippet sn0_0()}<C3 />{/snippet}
{#snippet sn0_1()}<C7 />{/snippet}
<i id="m1"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
