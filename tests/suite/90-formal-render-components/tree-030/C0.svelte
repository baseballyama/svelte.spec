<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	console.log('init r 1');
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
