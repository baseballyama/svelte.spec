<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	const alts5 = [C16, C19];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.1"></i>
<D5 />
