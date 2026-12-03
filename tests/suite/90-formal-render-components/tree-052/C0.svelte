<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	setContext('c', 7);
	console.log('got r 1 ' + String(getContext('c')));
	console.log('had r 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run r 3');
		return () => console.log('teardown r 3 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C10 />
