<script>
	import { getAllContexts, getContext, hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('got 0.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null)));
	console.log('keys 0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1 3 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.1 4');
		return () => console.log('teardown 0.1 4 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
{#if st.s1 === 0}<C3 />{/if}
<C4 />
