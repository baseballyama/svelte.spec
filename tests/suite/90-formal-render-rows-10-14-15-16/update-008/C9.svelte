<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('got 1 0 ' + String(getContext('a')));
	console.log('init 1 1');
	$effect(() => {
		console.log('run 1 2');
	});
	console.log('got 1 3 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1 4');
	});
	const alts3 = [C10, C11, C14];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m1"></i>
<D3 />
{#if st.s5 === 0}<C15 />{/if}
