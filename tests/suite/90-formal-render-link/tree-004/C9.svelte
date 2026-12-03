<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	console.log('init 2.1.0 0');
	console.log('had 2.1.0 1 ' + hasContext('a'));
</script>

<i id="m2.1.0"></i>
{#if st.s6 === 0}<C10 />{/if}
