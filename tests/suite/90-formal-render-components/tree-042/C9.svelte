<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('got 0.1 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1 1');
	});
	console.log('keys 0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.1 3');
	const alts3 = [C10, C14, C15];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.1"></i>
<D3 />
