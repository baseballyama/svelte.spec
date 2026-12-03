<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C5 />{/snippet}
{#snippet sn0_2()}<C11 />{/snippet}
{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C19 />{/snippet}
{#snippet sn4_2()}<C20 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
