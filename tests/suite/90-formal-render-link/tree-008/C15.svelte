<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	console.log('keys 1.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.1.0"></i>
{#if st.s6 === 0}<C16 />{/if}
<C17 />
