<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	console.log('got 0.1 0 ' + String(getContext('a')));
	setContext('b', 5);
	onMount(() => {
		console.log('run 0.1 2');
	});
	console.log('init 0.1 3');
	console.log('keys 0.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1"></i>
{#if st.s2 === 0}<C9 />{/if}
