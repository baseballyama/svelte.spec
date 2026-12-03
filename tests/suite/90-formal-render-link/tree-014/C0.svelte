<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C19 from './C19.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run r 1');
	});
	const alts3 = [C13, C19];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="mr"></i>
<C1 />
<C12 />
<D3 />
