<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C35 from './C35.svelte';
	import C37 from './C37.svelte';
	onMount(() => {
		console.log('run 2.1 0');
	});
	$effect(() => {
		console.log('run 2.1 1');
		return () => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null));
	});
	$effect(() => {
		console.log('run 2.1 2');
		return () => console.log('teardown 2.1 2 ' + (document.getElementById('m2.1') !== null));
	});
	const alts16 = [C35, C37];
	let D16 = $derived(st.s16 == null ? null : alts16[st.s16]);
</script>

<i id="m2.1"></i>
<D16 />
