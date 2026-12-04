<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	console.log('got 1.1.2 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.1.2 1 ' + (document.getElementById('m1.1.2') !== null)));
	setContext('b', 9);
	console.log('got 1.1.2 3 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.1.2 4 ' + (document.getElementById('m1.1.2') !== null)));
	$effect(() => {
		console.log('run 1.1.2 5');
		return () => console.log('teardown 1.1.2 5 ' + (document.getElementById('m1.1.2') !== null));
	});
</script>

<i id="m1.1.2"></i>
{#if st.s6 === 0}<C17 />{/if}
