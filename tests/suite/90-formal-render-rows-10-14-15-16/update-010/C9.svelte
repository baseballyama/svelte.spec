<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	setContext('c', 1);
	console.log('init 1.0.0 1');
	onDestroy(() => console.log('teardown 1.0.0 2 ' + (document.getElementById('m1.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 1.0.0 3');
	});
	console.log('had 1.0.0 4 ' + hasContext('c'));
	const alts5 = [C10, C11, C12];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

<i id="m1.0.0"></i>
<D5 />
<C13 />
