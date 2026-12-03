<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 1.2.0.1 0');
		return () => console.log('teardown 1.2.0.1 0 ' + (document.getElementById('m1.2.0.1') !== null));
	});
	const alts4 = [C15, C16];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1.2.0.1"></i>
<D4 />
<C17 />
