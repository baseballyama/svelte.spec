<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
</script>

<i id="mr"></i>
<C1 />
{#if st.s0 === 0}<C2 />{/if}
