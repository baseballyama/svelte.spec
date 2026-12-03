<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	console.log('init 0.1 0');
	onMount(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
	const alts2 = [C6, C9, C10];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.1"></i>
<C3 />
<D2 />
