<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	import C22 from './C22.svelte';
	console.log('init 1 0');
	console.log('init 1 1');
	console.log('keys 1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1 3');
	$effect(() => {
		console.log('run 1 4');
		return () => console.log('teardown 1 4 ' + (document.getElementById('m1') !== null));
	});
</script>

<i id="m1"></i>
<C18 />
{#if st.s8 === 0}<C22 />{/if}
