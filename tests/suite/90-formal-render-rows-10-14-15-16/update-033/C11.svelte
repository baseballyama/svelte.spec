<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	onMount(() => {
		console.log('run 0.0.1.2 0');
	});
	$effect(() => {
		console.log('run 0.0.1.2 1');
		return () => console.log('teardown 0.0.1.2 1 ' + (document.getElementById('m0.0.1.2') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.2 2');
		return () => console.log('teardown 0.0.1.2 2 ' + (document.getElementById('m0.0.1.2') !== null));
	});
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C13 />{/snippet}
<i id="m0.0.1.2"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
