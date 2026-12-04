<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	setContext('a', 4);
	onDestroy(() => console.log('teardown 1.0.0 1 ' + (document.getElementById('m1.0.0') !== null)));
	setContext('c', 9);
	$effect(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
	const alts5 = [C22, C23, C24];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.0.0"></i>
<D5 />
