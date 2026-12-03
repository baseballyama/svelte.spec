<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('got 0.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null)));
</script>

{#snippet sn4_0()}<C13 />{/snippet}
{#snippet sn4_1()}<C14 />{/snippet}
<i id="m0.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
<C15 />
