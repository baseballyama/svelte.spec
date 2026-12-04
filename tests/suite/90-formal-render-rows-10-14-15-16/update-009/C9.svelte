<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	let { sn5_0, sn5_1 } = $props();
	setContext('a', 7);
	onMount(() => {
		console.log('run 1 1');
		return () => console.log('teardown 1 1 ' + (document.getElementById('m1') !== null));
	});
	const alts3 = [C10, C11];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m1"></i>
<D3 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
