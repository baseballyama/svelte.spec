<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	console.log('init r 0');
	console.log('got r 1 ' + String(getContext('a')));
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C2 />
