<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run 2 0');
		return () => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null));
	});
	console.log('keys 2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 2 2');
	console.log('init 2 3');
	onMount(() => {
		console.log('run 2 4');
		return () => console.log('teardown 2 4 ' + (document.getElementById('m2') !== null));
	});
	const alts3 = [C12, C16];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m2"></i>
<D3 />
