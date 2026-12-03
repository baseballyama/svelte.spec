<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	console.log('got 2.0 0 ' + String(getContext('b')));
	console.log('got 2.0 1 ' + String(getContext('b')));
</script>

<i id="m2.0"></i>
{#if st.s3 === 0}<C5 />{/if}
