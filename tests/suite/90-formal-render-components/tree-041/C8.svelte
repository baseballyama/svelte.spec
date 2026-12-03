<script>
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
</script>

{#snippet sn3_0()}<C9 />{/snippet}
{#snippet sn3_1()}<C10 />{/snippet}
{#snippet sn3_2()}<C14 />{/snippet}
<i id="m1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
<C15 />
