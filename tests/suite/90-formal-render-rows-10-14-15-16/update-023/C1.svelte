<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('got 0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0 1');
	});
	onDestroy(() => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null)));
</script>

{#snippet sn0_0()}<C2 />{/snippet}
{#snippet sn0_1()}<C3 />{/snippet}
<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
{#if st.s1 === 0}<C4 />{/if}
