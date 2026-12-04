<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.2.1 1 ' + (document.getElementById('m1.2.1') !== null)));
	console.log('got 1.2.1 2 ' + String(getContext('c')));
</script>

<i id="m1.2.1"></i>
{#if st.s2 === 0}<C11 />{/if}
