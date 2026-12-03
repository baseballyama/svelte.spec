<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	const alts3 = [C10, C11];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="mr"></i>
<C1 />
<D3 />
