<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	console.log('got 1.0.1 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.1 1');
		return () => console.log('teardown 1.0.1 1 ' + (document.getElementById('m1.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.0.1 2');
	});
</script>

<i id="m1.0.1"></i>
{#if st.s4 === 0}<C12 />{/if}
<C13 />
