<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0 0');
	});
	console.log('had 0.0.0 1 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0 3');
		return () => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C3 />{/snippet}
{#snippet sn1_1()}<C4 />{/snippet}
<i id="m0.0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
