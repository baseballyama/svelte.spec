<script>
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
</script>

{#snippet sn1_0()}<C6 />{/snippet}
{#snippet sn1_1()}<C7 />{/snippet}
<i id="m0.1"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
{#if st.s2 === 0}<C8 />{/if}
