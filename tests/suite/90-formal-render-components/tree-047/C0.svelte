<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	console.log('had r 0 ' + hasContext('a'));
	const alts0 = [C1, C4];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
