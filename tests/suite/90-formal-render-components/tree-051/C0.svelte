<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	$effect(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	$effect(() => {
		console.log('run r 2');
	});
	console.log('got r 3 ' + String(getContext('b')));
	console.log('had r 4 ' + hasContext('b'));
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
