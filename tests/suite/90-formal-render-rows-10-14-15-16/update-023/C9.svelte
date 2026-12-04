<script>
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import C18 from './C18.svelte';
</script>

{#snippet sn4_0()}<C10 />{/snippet}
{#snippet sn4_1()}<C14 />{/snippet}
<i id="m2.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
<C18 />
