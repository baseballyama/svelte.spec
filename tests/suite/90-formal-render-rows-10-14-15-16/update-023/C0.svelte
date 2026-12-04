<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C21 from './C21.svelte';
	import C31 from './C31.svelte';
</script>

{#snippet sn3_0()}<C9 />{/snippet}
{#snippet sn3_1()}<C21 />{/snippet}
{#snippet sn3_2()}<C31 />{/snippet}
<i id="mr"></i>
<C1 />
<C6 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
