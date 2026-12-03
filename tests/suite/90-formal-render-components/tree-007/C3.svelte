<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	onDestroy(() => console.log('teardown 0.0.1 0 ' + (document.getElementById('m0.0.1') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.1 1');
	});
	onMount(() => {
		console.log('run 0.0.1 2');
		return () => console.log('teardown 0.0.1 2 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
{#if st.s1 === 0}<C4 />{/if}
<C5 />
