<script>
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
</script>

{#snippet sn2_0()}<C9 />{/snippet}
{#snippet sn2_1()}<C10 />{/snippet}
{#snippet sn2_2()}<C11 />{/snippet}
<i id="m1.1"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
