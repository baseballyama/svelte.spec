<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	$effect(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	setContext('b', 3);
	const alts3 = [C12, C13, C21];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="mr"></i>
<C1 />
<D3 />
<C22 />
