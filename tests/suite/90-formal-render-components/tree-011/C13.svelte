<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 1.1 0');
	});
	setContext('b', 4);
	onMount(() => {
		console.log('run 1.1 2');
		return () => console.log('teardown 1.1 2 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
{#if st.s4 === 0}<C14 />{/if}
{#if st.s5 === 0}<C17 />{/if}
