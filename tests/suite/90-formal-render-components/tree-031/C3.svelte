<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('init 1.0.0 0');
	setContext('c', 9);
	console.log('got 1.0.0 2 ' + String(getContext('c')));
	console.log('init 1.0.0 3');
	console.log('keys 1.0.0 4 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0 5');
		return () => console.log('teardown 1.0.0 5 ' + (document.getElementById('m1.0.0') !== null));
	});
</script>

<i id="m1.0.0"></i>
<C4 />
{#if st.s2 === 0}<C5 />{/if}
