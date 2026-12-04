<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C16 from './C16.svelte';
	setContext('c', 8);
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C9 />
<C16 />
