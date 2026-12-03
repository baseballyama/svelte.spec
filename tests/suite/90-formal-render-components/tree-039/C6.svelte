<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 0.0.0.2 0');
		return () => console.log('teardown 0.0.0.2 0 ' + (document.getElementById('m0.0.0.2') !== null));
	});
	const alts3 = [C7, C8];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.0.0.2"></i>
<D3 />
