<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	setContext('a', 4);
	const alts8 = [C28, C29];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.1"></i>
<D8 />
