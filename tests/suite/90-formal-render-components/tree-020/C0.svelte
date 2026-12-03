<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';
	import C14 from './C14.svelte';
	setContext('c', 3);
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C8 />{/snippet}
{#snippet sn0_2()}<C14 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
