<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('keys 1.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.1 1');
		return () => console.log('teardown 1.0.0.1 1 ' + (document.getElementById('m1.0.0.1') !== null));
	});
</script>

<i id="m1.0.0.1"></i>
{#if st.s4 === 0}<C13 />{/if}
<C14 />
