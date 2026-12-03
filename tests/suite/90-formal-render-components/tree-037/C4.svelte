<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 1 0');
		return () => console.log('teardown 1 0 ' + (document.getElementById('m1') !== null));
	});
	console.log('had 1 1 ' + hasContext('b'));
	console.log('init 1 2');
	setContext('a', 8);
	console.log('got 1 4 ' + String(getContext('b')));
	const alts1 = [C5, C7];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m1"></i>
<D1 />
{#if st.s3 === 0}<C8 />{/if}
