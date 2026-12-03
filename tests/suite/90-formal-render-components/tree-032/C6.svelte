<script>
	import { hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	console.log('had 0.0.1.1 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.0.1.1 1 ' + (document.getElementById('m0.0.1.1') !== null)));
	const alts3 = [C7, C8];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.0.1.1"></i>
<D3 />
<C9 />
