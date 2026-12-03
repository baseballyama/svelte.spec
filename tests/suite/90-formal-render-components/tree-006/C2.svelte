<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null)));
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	console.log('keys 0.0 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
	console.log('got 0.0 4 ' + String(getContext('c')));
</script>

<i id="m0.0"></i>
<C3 />
{#if st.s0 === 0}<C4 />{/if}
