<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	onMount(() => {
		console.log('run 0.1.1.1 0');
		return () => console.log('teardown 0.1.1.1 0 ' + (document.getElementById('m0.1.1.1') !== null));
	});
	const alts4 = [C11, C12];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.1.1.1"></i>
<C10 />
<D4 />
