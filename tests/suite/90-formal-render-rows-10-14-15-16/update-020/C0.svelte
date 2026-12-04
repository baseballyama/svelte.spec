<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown r 0 ' + (document.getElementById('mr') !== null)));
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C4 />
