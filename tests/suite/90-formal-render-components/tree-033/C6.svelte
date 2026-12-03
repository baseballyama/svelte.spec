<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C10 from './C10.svelte';
	console.log('got 1.1 0 ' + String(getContext('a')));
	console.log('keys 1.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.1 2');
	});
	console.log('init 1.1 3');
	const alts3 = [C7, C10];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m1.1"></i>
<D3 />
