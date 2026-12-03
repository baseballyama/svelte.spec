<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('keys 0.1.2 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.1.2 1');
	});
	onMount(() => {
		console.log('run 0.1.2 2');
	});
</script>

<i id="m0.1.2"></i>
{#if st.s4 === 0}<C14 />{/if}
<C15 />
