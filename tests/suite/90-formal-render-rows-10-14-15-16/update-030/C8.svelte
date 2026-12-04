<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C13 from './C13.svelte';
	console.log('got 0.1 0 ' + String(getContext('c')));
	console.log('keys 0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1 3');
		return () => console.log('teardown 0.1 3 ' + (document.getElementById('m0.1') !== null));
	});
	const alts4 = [C10, C13];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.1"></i>
{#if st.s3 === 0}<C9 />{/if}
<D4 />
