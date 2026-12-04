<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('got r 1 ' + String(getContext('b')));
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
