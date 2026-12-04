<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
