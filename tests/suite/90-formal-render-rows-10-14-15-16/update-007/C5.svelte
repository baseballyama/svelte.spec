<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run 0.1.0.1 0');
		return () => console.log('teardown 0.1.0.1 0 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.1 1');
	});
	onDestroy(() => console.log('teardown 0.1.0.1 2 ' + (document.getElementById('m0.1.0.1') !== null)));
	console.log('got 0.1.0.1 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.1.0.1 4');
		return () => console.log('teardown 0.1.0.1 4 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

{#snippet sn3_0()}<C6 />{/snippet}
{#snippet sn3_1()}<C7 />{/snippet}
{#snippet sn4_0()}<C8 />{/snippet}
{#snippet sn4_1()}<C9 />{/snippet}
<i id="m0.1.0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
