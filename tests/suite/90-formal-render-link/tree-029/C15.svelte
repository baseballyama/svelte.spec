<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	setContext('b', 5);
	console.log('got 1.0.0.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.0.0.0 2');
		return () => console.log('teardown 1.0.0.0 2 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	console.log('keys 1.0.0.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0.0 4 ' + String(getContext('b')));
</script>

<i id="m1.0.0.0"></i>
<C16 />
{#if st.s7 === 0}<C17 />{/if}
