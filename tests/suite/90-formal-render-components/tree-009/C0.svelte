<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	console.log('got r 1 ' + String(getContext('a')));
	console.log('got r 2 ' + String(getContext('a')));
</script>

<i id="mr"></i>
<C1 />
{#if st.s0 === 0}<C2 />{/if}
{#if st.s2 === 0}<C5 />{/if}
