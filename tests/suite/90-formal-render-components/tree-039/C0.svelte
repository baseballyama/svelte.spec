<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C13 from './C13.svelte';
	import C20 from './C20.svelte';
	import C34 from './C34.svelte';
	import C39 from './C39.svelte';
	console.log('got r 0 ' + String(getContext('c')));
	console.log('got r 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init r 2');
	});
	console.log('got r 3 ' + String(getContext('c')));
</script>

{#snippet sn8_0()}<C20 />{/snippet}
{#snippet sn8_1()}<C34 />{/snippet}
{#snippet sn8_2()}<C39 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{#if st.s5 === 0}<C13 />{/if}
{@render (st.s8 == null ? null : [sn8_0, sn8_1, sn8_2][st.s8])?.()}
