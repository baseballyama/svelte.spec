<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('had 0.1.0 0 ' + hasContext('a'));
	const alts3 = [C13, C14, C15];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.1.0"></i>
<C12 />
<D3 />
