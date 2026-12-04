<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run 1.2.0 0');
	});
	setContext('a', 6);
	console.log('init 1.2.0 2');
	onDestroy(() => console.log('teardown 1.2.0 3 ' + (document.getElementById('m1.2.0') !== null)));
	const alts1 = [C7, C8, C9];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m1.2.0"></i>
<D1 />
