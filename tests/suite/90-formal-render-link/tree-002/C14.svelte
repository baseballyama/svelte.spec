<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('had 2.1 0 ' + hasContext('b'));
	console.log('init 2.1 1');
	console.log('init 2.1 2');
	onMount(() => {
		console.log('run 2.1 3');
		return () => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null));
	});
	onDestroy(() => console.log('teardown 2.1 4 ' + (document.getElementById('m2.1') !== null)));
	const alts6 = [C15, C16];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2.1"></i>
<D6 />
