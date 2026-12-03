<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run 1 0');
	});
	console.log('keys 1 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1 2');
	});
</script>

<i id="m1"></i>
<C3 />
{#if st.s0 === 0}<C4 />{/if}
