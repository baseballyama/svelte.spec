<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C12 from './C12.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	console.log('got r 0 ' + String(getContext('c')));
	setContext('c', 8);
	$effect(() => {
		console.log('run r 2');
	});
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C21 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
{#if st.s7 === 0}<C22 />{/if}
