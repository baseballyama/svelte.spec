<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0 0');
	});
	onMount(() => {
		console.log('run 0.0.1.0 1');
		return () => console.log('teardown 0.0.1.0 1 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	console.log('keys 0.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.0.1.0 3 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.0.1.0 4 ' + (document.getElementById('m0.0.1.0') !== null)));
</script>

<i id="m0.0.1.0"></i>
{#if st.s3 === 0}<C7 />{/if}
<C8 />
