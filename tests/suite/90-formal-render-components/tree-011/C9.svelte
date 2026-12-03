<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('got 0.1 0 ' + String(getContext('c')));
	console.log('got 0.1 1 ' + String(getContext('c')));
</script>

<i id="m0.1"></i>
{#if st.s2 === 0}<C10 />{/if}
<C11 />
