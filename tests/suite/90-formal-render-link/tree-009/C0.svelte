<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C11 from './C11.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys r 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 2);
	$effect(() => {
		console.log('run r 3');
		return () => console.log('teardown r 3 ' + (document.getElementById('mr') !== null));
	});
	console.log('had r 4 ' + hasContext('a'));
</script>

<i id="mr"></i>
<C1 />
{#if st.s0 === 0}<C3 />{/if}
<C11 />
