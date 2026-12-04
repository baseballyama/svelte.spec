<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0 0 ' + String(getContext('a')));
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0 2');
		return () => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
{#if st.s1 === 0}<C2 />{/if}
<C6 />
