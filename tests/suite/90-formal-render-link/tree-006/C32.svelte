<script>
	import { getContext, hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C33 from './C33.svelte';
	import C34 from './C34.svelte';
	import C35 from './C35.svelte';
	console.log('got 2.0.1 0 ' + String(getContext('b')));
	setContext('b', 9);
	console.log('got 2.0.1 2 ' + String(getContext('c')));
	console.log('had 2.0.1 3 ' + hasContext('c'));
	onMount(() => {
		console.log('run 2.0.1 4');
	});
	onDestroy(() => console.log('teardown 2.0.1 5 ' + (document.getElementById('m2.0.1') !== null)));
	const alts13 = [C33, C34];
	let D13 = $derived(st.s13 == null ? null : alts13[st.s13]);
</script>

<i id="m2.0.1"></i>
<D13 />
<C35 />
