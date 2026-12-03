<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run 0.2 0');
		return () => console.log('teardown 0.2 0 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
{#if st.s1 === 0}<C4 />{/if}
