<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.1 2');
		return () => console.log('teardown 1.1 2 ' + (document.getElementById('m1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.1 3 ' + (document.getElementById('m1.1') !== null)));
</script>

{#snippet sn0_0()}<C7 />{/snippet}
{#snippet sn0_1()}<C8 />{/snippet}
<i id="m1.1"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
