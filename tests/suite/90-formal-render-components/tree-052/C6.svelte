<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('had 0.0.1.1 0 ' + hasContext('c'));
	setContext('a', 1);
	onMount(() => {
		console.log('run 0.0.1.1 2');
		return () => console.log('teardown 0.0.1.1 2 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	console.log('init 0.0.1.1 3');
	onDestroy(() => console.log('teardown 0.0.1.1 4 ' + (document.getElementById('m0.0.1.1') !== null)));
	const alts3 = [C7, C8];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.0.1.1"></i>
<D3 />
