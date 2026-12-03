<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 0.1.1 0');
	});
	console.log('init 0.1.1 1');
</script>

<i id="m0.1.1"></i>
{#if st.s4 === 0}<C16 />{/if}
{#if st.s5 === 0}<C17 />{/if}
