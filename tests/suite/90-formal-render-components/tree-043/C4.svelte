<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('had 0.2.0.0 0 ' + hasContext('a'));
	console.log('init 0.2.0.0 1');
	$effect(() => {
		console.log('run 0.2.0.0 2');
		return () => console.log('teardown 0.2.0.0 2 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	const alts3 = [C6, C7];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m0.2.0.0"></i>
{#if st.s2 === 0}<C5 />{/if}
<D3 />
