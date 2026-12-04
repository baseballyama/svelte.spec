<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	let { sn4_0, sn4_1, sn4_2 } = $props();
	console.log('got 1 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1 1');
	});
	setContext('c', 4);
</script>

<i id="m1"></i>
{#if st.s3 === 0}<C8 />{/if}
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
