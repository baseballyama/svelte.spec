<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	onMount(() => {
		console.log('run 2.2.1.1 0');
		return () => console.log('teardown 2.2.1.1 0 ' + (document.getElementById('m2.2.1.1') !== null));
	});
	console.log('got 2.2.1.1 1 ' + String(getContext('c')));
	console.log('had 2.2.1.1 2 ' + hasContext('a'));
	$effect(() => {
		console.log('run 2.2.1.1 3');
		return () => console.log('teardown 2.2.1.1 3 ' + (document.getElementById('m2.2.1.1') !== null));
	});
</script>

{#snippet sn5_0()}<C15 />{/snippet}
{#snippet sn5_1()}<C16 />{/snippet}
{#snippet sn5_2()}<C17 />{/snippet}
<i id="m2.2.1.1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
<C18 />
