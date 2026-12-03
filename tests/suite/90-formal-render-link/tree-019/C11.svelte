<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.2.0.0 1 ' + (document.getElementById('m1.2.0.0') !== null)));
</script>

<i id="m1.2.0.0"></i>
<C12 />
{#if st.s3 === 0}<C13 />{/if}
