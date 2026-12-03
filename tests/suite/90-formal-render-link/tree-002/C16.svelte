<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	console.log('got 2.1.0.1 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.1.0.1 1');
	});
	onDestroy(() => console.log('teardown 2.1.0.1 2 ' + (document.getElementById('m2.1.0.1') !== null)));
</script>

{#snippet sn7_0()}<C17 />{/snippet}
{#snippet sn7_1()}<C18 />{/snippet}
<i id="m2.1.0.1"></i>
{@render (st.s7 == null ? null : [sn7_0, sn7_1][st.s7])?.()}
