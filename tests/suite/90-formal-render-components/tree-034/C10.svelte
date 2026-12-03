<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.1.0.0 0');
		return () => console.log('teardown 0.1.0.0 0 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
{#if st.s5 === 0}<C11 />{/if}
