<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	console.log('keys 0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0 1 ' + String(getContext('b')));
	setContext('c', 5);
</script>

{#snippet sn0_0()}<C2 />{/snippet}
{#snippet sn0_1()}<C7 />{/snippet}
{#snippet sn0_2()}<C11 />{/snippet}
<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<C12 />
