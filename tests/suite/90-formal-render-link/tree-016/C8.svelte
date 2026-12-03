<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	$effect(() => {
		console.log('run 0.0.1 0');
	});
	setContext('a', 5);
	console.log('keys 0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	const alts3 = [C9, C10, C11];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.0.1"></i>
<D3 />
