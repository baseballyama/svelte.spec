<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('had 0.0.2 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 0.0.2 1');
	});
	console.log('init 0.0.2 2');
	console.log('init 0.0.2 3');
	console.log('keys 0.0.2 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.2"></i>
{#if st.s3 === 0}<C10 />{/if}
{#if st.s4 === 0}<C11 />{/if}
