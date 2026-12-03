<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('got r 1 ' + String(getContext('b')));
</script>

{#snippet sn0_0()}<C3 />{/snippet}
{#snippet sn0_1()}<C6 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
