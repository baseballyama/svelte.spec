<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	setContext('b', 7);
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C6 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
