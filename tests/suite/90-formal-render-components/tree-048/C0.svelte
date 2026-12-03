<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	$effect(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	$effect.pre(() => {
		console.log('init r 1');
	});
	const alts0 = [C1, C5];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
