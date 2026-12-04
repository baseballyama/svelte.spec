<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	console.log('keys 2 0 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2"></i>
<C9 />
{#if st.s1 === 0}<C11 />{/if}
