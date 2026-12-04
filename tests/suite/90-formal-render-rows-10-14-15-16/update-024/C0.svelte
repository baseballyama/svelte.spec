<script>
	import { hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	console.log('had r 0 ' + hasContext('b'));
	setContext('a', 7);
	console.log('init r 2');
	console.log('init r 3');
	$effect(() => {
		console.log('run r 4');
	});
	const alts0 = [C1, C2, C5];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
