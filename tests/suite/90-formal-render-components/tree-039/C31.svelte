<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C32 from './C32.svelte';
	import C33 from './C33.svelte';
	console.log('had 2.0.1.1 0 ' + hasContext('a'));
	setContext('c', 8);
	onMount(() => {
		console.log('run 2.0.1.1 2');
	});
	console.log('had 2.0.1.1 3 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.0.1.1 4 ' + (document.getElementById('m2.0.1.1') !== null)));
	const alts15 = [C32, C33];
	let D15 = $derived(st.s15 == null ? null : alts15[st.s15]);
</script>

<i id="m2.0.1.1"></i>
<D15 />
