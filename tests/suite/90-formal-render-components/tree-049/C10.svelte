<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	console.log('got 1.0.1 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.1 1');
	});
</script>

<i id="m1.0.1"></i>
<C11 />
{#if st.s3 === 0}<C12 />{/if}
