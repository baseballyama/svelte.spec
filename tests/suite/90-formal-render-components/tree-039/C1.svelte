<script>
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	$effect(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	const alts1 = [C2, C4, C6];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
<C9 />
