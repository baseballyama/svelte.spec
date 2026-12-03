<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	console.log('had 0.2.1.1 0 ' + hasContext('a'));
	console.log('got 0.2.1.1 1 ' + String(getContext('c')));
	console.log('had 0.2.1.1 2 ' + hasContext('c'));
	setContext('b', 8);
	setContext('a', 5);
	onDestroy(() => console.log('teardown 0.2.1.1 5 ' + (document.getElementById('m0.2.1.1') !== null)));
</script>

<i id="m0.2.1.1"></i>
{#if st.s5 === 0}<C17 />{/if}
<C18 />
