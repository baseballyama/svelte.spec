<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	console.log('got 0.2.0 0 ' + String(getContext('a')));
</script>

<i id="m0.2.0"></i>
{#if st.s7 === 0}<C23 />{/if}
