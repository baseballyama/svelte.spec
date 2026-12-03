<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('keys 1.0 0 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C13 />{/snippet}
<i id="m1.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
{#if st.s5 === 0}<C14 />{/if}
