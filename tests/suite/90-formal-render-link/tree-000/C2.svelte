<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('had 0.0.0.0 0 ' + hasContext('a'));
	console.log('had 0.0.0.0 1 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	const alts2 = [C3, C4, C5];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
	const alts3 = [C6, C7];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.0.0.0"></i>
<D2 />
<D3 />
