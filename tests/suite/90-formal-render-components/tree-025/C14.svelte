<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('got 0.1.2 0 ' + String(getContext('a')));
	console.log('keys 0.1.2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.2 2 ' + String(getContext('a')));
	console.log('had 0.1.2 3 ' + hasContext('a'));
	console.log('got 0.1.2 4 ' + String(getContext('a')));
</script>

<i id="m0.1.2"></i>
{#if st.s6 === 0}<C15 />{/if}
<C16 />
