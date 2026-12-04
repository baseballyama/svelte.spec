<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	setContext('c', 7);
	setContext('c', 3);
	console.log('had 0.0.1 2 ' + hasContext('b'));
	console.log('got 0.0.1 3 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.1 4 ' + (document.getElementById('m0.0.1') !== null)));
</script>

<i id="m0.0.1"></i>
{#if st.s2 === 0}<C5 />{/if}
