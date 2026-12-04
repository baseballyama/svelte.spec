<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	$effect(() => {
		console.log('run 2.1.0 0');
		return () => console.log('teardown 2.1.0 0 ' + (document.getElementById('m2.1.0') !== null));
	});
	setContext('b', 1);
	const alts6 = [C20, C21];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2.1.0"></i>
<D6 />
<C22 />
