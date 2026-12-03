<script>
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<C6 />
