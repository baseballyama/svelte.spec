<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C37 from './C37.svelte';
	import C38 from './C38.svelte';
	import C39 from './C39.svelte';
	onDestroy(() => console.log('teardown 2.0.1.0 0 ' + (document.getElementById('m2.0.1.0') !== null)));
	console.log('had 2.0.1.0 1 ' + hasContext('c'));
	onMount(() => {
		console.log('run 2.0.1.0 2');
		return () => console.log('teardown 2.0.1.0 2 ' + (document.getElementById('m2.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1.0 3');
	});
	console.log('init 2.0.1.0 4');
	$effect(() => {
		console.log('run 2.0.1.0 5');
		return () => console.log('teardown 2.0.1.0 5 ' + (document.getElementById('m2.0.1.0') !== null));
	});
</script>

{#snippet sn11_0()}<C37 />{/snippet}
{#snippet sn11_1()}<C38 />{/snippet}
{#snippet sn11_2()}<C39 />{/snippet}
<i id="m2.0.1.0"></i>
{@render (st.s11 == null ? null : [sn11_0, sn11_1, sn11_2][st.s11])?.()}
