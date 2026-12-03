<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C16 from './C16.svelte';
	console.log('got 1.0 0 ' + String(getContext('b')));
	setContext('b', 2);
	$effect.pre(() => {
		console.log('init 1.0 2');
	});
	setContext('c', 7);
	setContext('a', 7);
	const alts5 = [C12, C13, C16];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.0"></i>
<D5 />
