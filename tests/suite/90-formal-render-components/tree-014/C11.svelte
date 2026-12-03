<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	onDestroy(() => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null)));
</script>

<i id="m0.1"></i>
{#if st.s5 === 0}<C12 />{/if}
