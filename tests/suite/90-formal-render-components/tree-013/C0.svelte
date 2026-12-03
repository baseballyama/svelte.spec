<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C18 from './C18.svelte';
</script>

{#snippet sn3_0()}<C10 />{/snippet}
{#snippet sn3_1()}<C11 />{/snippet}
{#snippet sn3_2()}<C18 />{/snippet}
<i id="mr"></i>
<C1 />
<C2 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
