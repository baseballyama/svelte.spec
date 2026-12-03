<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1 0');
	});
	onMount(() => {
		console.log('run 0.0.1 1');
		return () => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null));
	});
	const alts1 = [C6, C7];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
	const alts2 = [C8, C9, C10];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1"></i>
<D1 />
<D2 />
