<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C14 from './C14.svelte';
	console.log('got 1.0 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null)));
	$effect(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn4_0()}<C11 />{/snippet}
{#snippet sn4_1()}<C14 />{/snippet}
<i id="m1.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
