<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C10 from './C10.svelte';
	$effect(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	console.log('init r 1');
	setContext('a', 4);
	$effect.pre(() => {
		console.log('init r 3');
	});
	const alts0 = [C1, C2];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
<C10 />
