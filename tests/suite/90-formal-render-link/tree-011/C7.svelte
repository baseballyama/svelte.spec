<script>
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
</script>

{#snippet sn1_0()}<C8 />{/snippet}
{#snippet sn1_1()}<C9 />{/snippet}
<i id="m1.1"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
