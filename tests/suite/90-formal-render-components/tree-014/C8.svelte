<script>
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
</script>

{#snippet sn4_0()}<C9 />{/snippet}
{#snippet sn4_1()}<C10 />{/snippet}
<i id="m0.0.0.2"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
