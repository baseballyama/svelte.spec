<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run 0.2.0 0');
	});
	$effect.pre(() => {
		console.log('init 0.2.0 1');
	});
	console.log('got 0.2.0 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.2.0 3');
	});
</script>

<i id="m0.2.0"></i>
<C5 />
{#if st.s1 === 0}<C6 />{/if}
