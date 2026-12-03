<script>
	import { hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C11 from './C11.svelte';
	console.log('had r 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
	const alts0 = [C1, C2, C11];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
