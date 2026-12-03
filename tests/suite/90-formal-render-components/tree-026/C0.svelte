<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	$effect(() => {
		console.log('run r 1');
	});
	setContext('b', 4);
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{#if st.s1 === 0}<C2 />{/if}
