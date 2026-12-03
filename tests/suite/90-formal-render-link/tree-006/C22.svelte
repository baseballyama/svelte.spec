<script>
	import { getAllContexts, getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	$effect.pre(() => {
		console.log('init 1.2 0');
	});
	console.log('had 1.2 1 ' + hasContext('c'));
	console.log('keys 1.2 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.2 3');
	});
	console.log('got 1.2 4 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.2 5');
		return () => console.log('teardown 1.2 5 ' + (document.getElementById('m1.2') !== null));
	});
</script>

<i id="m1.2"></i>
{#if st.s9 === 0}<C23 />{/if}
<C24 />
