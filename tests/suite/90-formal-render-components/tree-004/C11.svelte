<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('got 0.1.0 0 ' + String(getContext('a')));
	console.log('had 0.1.0 1 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 0.1.0 2');
	});
	setContext('c', 1);
	console.log('got 0.1.0 4 ' + String(getContext('a')));
	const alts3 = [C12, C13, C14];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.1.0"></i>
<D3 />
