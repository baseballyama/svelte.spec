<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 0.1 0');
	});
	console.log('got 0.1 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.1 2');
	});
</script>

{#snippet sn5_0()}<C15 />{/snippet}
{#snippet sn5_1()}<C19 />{/snippet}
<i id="m0.1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
