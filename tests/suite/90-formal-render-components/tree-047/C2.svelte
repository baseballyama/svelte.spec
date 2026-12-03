<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0 0');
	});
	$effect(() => {
		console.log('run 0.0.0 1');
	});
</script>

<i id="m0.0.0"></i>
{#if st.s1 === 0}<C3 />{/if}
