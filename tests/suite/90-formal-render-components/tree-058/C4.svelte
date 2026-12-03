<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	onMount(() => {
		console.log('run 2.0 0');
	});
</script>

<i id="m2.0"></i>
{#if st.s0 === 0}<C5 />{/if}
