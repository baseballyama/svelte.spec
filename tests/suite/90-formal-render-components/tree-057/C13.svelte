<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	$effect(() => {
		console.log('run 1.0 0');
	});
	onMount(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
	const alts6 = [C14, C15];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m1.0"></i>
<D6 />
