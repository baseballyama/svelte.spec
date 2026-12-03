<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('got 0.0.0 0 ' + String(getContext('c')));
	setContext('b', 2);
	console.log('had 0.0.0 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null)));
</script>

<i id="m0.0.0"></i>
{#if st.s1 === 0}<C3 />{/if}
<C4 />
