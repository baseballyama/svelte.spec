<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	console.log('keys 2.1 0 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1"></i>
{#if st.s7 === 0}<C20 />{/if}
<C21 />
