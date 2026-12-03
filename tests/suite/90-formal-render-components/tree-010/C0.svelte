<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
	console.log('got r 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run r 3');
	});
	setContext('c', 3);
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
