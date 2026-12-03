<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	onDestroy(() => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
{#if st.s1 === 0}<C2 />{/if}
<C3 />
