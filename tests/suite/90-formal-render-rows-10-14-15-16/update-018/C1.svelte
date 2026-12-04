<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0 2');
	});
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C3 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<C5 />
