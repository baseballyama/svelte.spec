<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 1.0.1 0');
		return () => console.log('teardown 1.0.1 0 ' + (document.getElementById('m1.0.1') !== null));
	});
</script>

<i id="m1.0.1"></i>
{#if st.s7 === 0}<C18 />{/if}
<C19 />
