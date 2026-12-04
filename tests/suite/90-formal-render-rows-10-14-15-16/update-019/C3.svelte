<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('got 1.0.0 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 1.0.0 1');
	});
	setContext('b', 1);
	const alts1 = [C5, C6, C7];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m1.0.0"></i>
<C4 />
<D1 />
