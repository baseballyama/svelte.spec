<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	setContext('c', 5);
	const alts2 = [C7, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m1.1.1"></i>
<D2 />
<C9 />
