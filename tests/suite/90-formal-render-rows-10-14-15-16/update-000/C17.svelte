<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	console.log('got 0.1.1.1 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.1.1.1 1');
	});
	console.log('got 0.1.1.1 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.1.1.1 3 ' + (document.getElementById('m0.1.1.1') !== null)));
</script>

<i id="m0.1.1.1"></i>
{#if st.s6 === 0}<C18 />{/if}
