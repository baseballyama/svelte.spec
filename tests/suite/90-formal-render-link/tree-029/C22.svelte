<script>
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
</script>

{#snippet sn10_0()}<C23 />{/snippet}
{#snippet sn10_1()}<C24 />{/snippet}
{#snippet sn10_2()}<C25 />{/snippet}
<i id="m1.0.1.0"></i>
{@render (st.s10 == null ? null : [sn10_0, sn10_1, sn10_2][st.s10])?.()}
