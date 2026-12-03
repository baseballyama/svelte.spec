<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	setContext('c', 8);
	setContext('b', 7);
	$effect.pre(() => {
		console.log('init r 2');
	});
	onMount(() => {
		console.log('run r 3');
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C2 />
{#if st.s1 === 0}<C3 />{/if}
