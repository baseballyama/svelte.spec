<script>
	import { hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	import C32 from './C32.svelte';
	console.log('had 2.1.1.2 0 ' + hasContext('c'));
	$effect(() => {
		console.log('run 2.1.1.2 1');
		return () => console.log('teardown 2.1.1.2 1 ' + (document.getElementById('m2.1.1.2') !== null));
	});
	console.log('had 2.1.1.2 2 ' + hasContext('c'));
	console.log('init 2.1.1.2 3');
	onDestroy(() => console.log('teardown 2.1.1.2 4 ' + (document.getElementById('m2.1.1.2') !== null)));
	const alts10 = [C30, C31, C32];
	let D10 = $derived(st.s10 == null ? null : alts10[st.s10]);
</script>

<i id="m2.1.1.2"></i>
<C29 />
<D10 />
