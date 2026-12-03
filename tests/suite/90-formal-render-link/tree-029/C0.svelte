<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	setContext('b', 3);
	console.log('got r 1 ' + String(getContext('c')));
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C13 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
{#if st.s5 === 0}<C14 />{/if}
