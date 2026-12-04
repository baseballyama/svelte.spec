<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C15 from './C15.svelte';
	import C17 from './C17.svelte';
	setContext('a', 5);
</script>

{#snippet sn3_0()}<C11 />{/snippet}
{#snippet sn3_1()}<C15 />{/snippet}
{#snippet sn3_2()}<C17 />{/snippet}
<i id="m0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
