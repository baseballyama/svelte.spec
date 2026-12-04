<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';
	import C17 from './C17.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
<C1 />
<C8 />
{#if st.s6 === 0}<C17 />{/if}
