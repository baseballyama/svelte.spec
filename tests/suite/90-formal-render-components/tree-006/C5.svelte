<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	console.log('got 0.1 0 ' + String(getContext('a')));
	console.log('got 0.1 1 ' + String(getContext('b')));
</script>

<i id="m0.1"></i>
{#if st.s1 === 0}<C6 />{/if}
