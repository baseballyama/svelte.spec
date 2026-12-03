<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	setContext('b', 8);
	console.log('init r 1');
	onMount(() => {
		console.log('run r 2');
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C2 />
