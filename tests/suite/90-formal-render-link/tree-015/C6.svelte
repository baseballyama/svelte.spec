<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C10 from './C10.svelte';
	console.log('keys 0.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 3);
	onMount(() => {
		console.log('run 0.1 2');
		return () => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
<C7 />
{#if st.s3 === 0}<C10 />{/if}
