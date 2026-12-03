<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	console.log('got 2 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2 1');
		return () => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null));
	});
	$effect(() => {
		console.log('run 2 2');
	});
	onMount(() => {
		console.log('run 2 3');
		return () => console.log('teardown 2 3 ' + (document.getElementById('m2') !== null));
	});
	onMount(() => {
		console.log('run 2 4');
		return () => console.log('teardown 2 4 ' + (document.getElementById('m2') !== null));
	});
	const alts6 = [C15, C16, C17];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2"></i>
<D6 />
