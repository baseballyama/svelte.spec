<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C14 from './C14.svelte';
	setContext('b', 2);
</script>

{#snippet sn2_0()}<C5 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
<C14 />
