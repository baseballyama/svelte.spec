<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C3 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
<C4 />
