<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	console.log('keys 2.2 0 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.2"></i>
{#if st.s6 === 0}<C24 />{/if}
<C25 />
