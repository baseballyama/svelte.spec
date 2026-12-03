<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run 0.1.1.0 0');
	});
	$effect(() => {
		console.log('run 0.1.1.0 1');
		return () => console.log('teardown 0.1.1.0 1 ' + (document.getElementById('m0.1.1.0') !== null));
	});
	$effect(() => {
		console.log('run 0.1.1.0 2');
		return () => console.log('teardown 0.1.1.0 2 ' + (document.getElementById('m0.1.1.0') !== null));
	});
	$effect(() => {
		console.log('run 0.1.1.0 3');
		return () => console.log('teardown 0.1.1.0 3 ' + (document.getElementById('m0.1.1.0') !== null));
	});
	const alts6 = [C15, C16];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m0.1.1.0"></i>
<C14 />
<D6 />
