<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C10 from './C10.svelte';
</script>

{#snippet sn1_0()}<C3 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
{#snippet sn1_2()}<C10 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
