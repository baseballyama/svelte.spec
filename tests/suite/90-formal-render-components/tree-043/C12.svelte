<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	onDestroy(() => console.log('teardown 1.0.1.1 0 ' + (document.getElementById('m1.0.1.1') !== null)));
	console.log('got 1.0.1.1 1 ' + String(getContext('c')));
	console.log('init 1.0.1.1 2');
	console.log('got 1.0.1.1 3 ' + String(getContext('c')));
	console.log('init 1.0.1.1 4');
	$effect(() => {
		console.log('run 1.0.1.1 5');
		return () => console.log('teardown 1.0.1.1 5 ' + (document.getElementById('m1.0.1.1') !== null));
	});
</script>

{#snippet sn6_0()}<C13 />{/snippet}
{#snippet sn6_1()}<C14 />{/snippet}
<i id="m1.0.1.1"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
