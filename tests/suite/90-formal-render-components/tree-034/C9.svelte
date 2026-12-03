<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	console.log('had 0.1 0 ' + hasContext('b'));
	console.log('got 0.1 1 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.1 2');
		return () => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1 3');
	});
	onMount(() => {
		console.log('run 0.1 4');
		return () => console.log('teardown 0.1 4 ' + (document.getElementById('m0.1') !== null));
	});
</script>

{#snippet sn6_0()}<C12 />{/snippet}
{#snippet sn6_1()}<C14 />{/snippet}
<i id="m0.1"></i>
{#if st.s4 === 0}<C10 />{/if}
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
