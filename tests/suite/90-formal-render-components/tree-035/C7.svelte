<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C11 from './C11.svelte';
	$effect.pre(() => {
		console.log('init 1 0');
	});
	setContext('b', 2);
	console.log('keys 1 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1 3');
		return () => console.log('teardown 1 3 ' + (document.getElementById('m1') !== null));
	});
</script>

<i id="m1"></i>
{#if st.s3 === 0}<C8 />{/if}
<C11 />
