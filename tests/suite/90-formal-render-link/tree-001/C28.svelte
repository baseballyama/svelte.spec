<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	$effect.pre(() => {
		console.log('init 2.1.1.0 0');
	});
	onDestroy(() => console.log('teardown 2.1.1.0 1 ' + (document.getElementById('m2.1.1.0') !== null)));
	console.log('had 2.1.1.0 2 ' + hasContext('a'));
	console.log('init 2.1.1.0 3');
	console.log('got 2.1.1.0 4 ' + String(getContext('c')));
	const alts10 = [C30, C31];
	let D10 = $derived(st.s10 == null ? null : alts10[st.s10]);
</script>

<i id="m2.1.1.0"></i>
<C29 />
<D10 />
