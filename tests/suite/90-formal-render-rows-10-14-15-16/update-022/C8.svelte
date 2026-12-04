<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
	const alts3 = [C9, C10, C11];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.1.0"></i>
<D3 />
