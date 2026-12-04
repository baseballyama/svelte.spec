<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C14 from './C14.svelte';
	setContext('c', 3);
	console.log('keys 1 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1 2 ' + (document.getElementById('m1') !== null)));
</script>

<i id="m1"></i>
{#if st.s4 === 0}<C9 />{/if}
<C14 />
