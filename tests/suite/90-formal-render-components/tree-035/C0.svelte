<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C7 from './C7.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got r 1 ' + String(getContext('b')));
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C7 />
