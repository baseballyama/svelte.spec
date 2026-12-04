<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	console.log('init 1.0 0');
	setContext('a', 9);
	onMount(() => {
		console.log('run 1.0 2');
	});
</script>

{#snippet sn5_0()}<C8 />{/snippet}
{#snippet sn5_1()}<C10 />{/snippet}
<i id="m1.0"></i>
{#if st.s3 === 0}<C6 />{/if}
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
