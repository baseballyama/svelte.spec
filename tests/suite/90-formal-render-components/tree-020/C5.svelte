<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('had 0.0.0.1 0 ' + hasContext('a'));
	console.log('keys 0.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 9);
	console.log('got 0.0.0.1 3 ' + String(getContext('a')));
</script>

<i id="m0.0.0.1"></i>
<C6 />
{#if st.s4 === 0}<C7 />{/if}
