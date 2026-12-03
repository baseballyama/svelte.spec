<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 1.1 0');
	});
	console.log('had 1.1 1 ' + hasContext('c'));
	console.log('got 1.1 2 ' + String(getContext('c')));
	console.log('got 1.1 3 ' + String(getContext('b')));
	console.log('init 1.1 4');
	onDestroy(() => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null)));
</script>

{#snippet sn4_0()}<C14 />{/snippet}
{#snippet sn4_1()}<C17 />{/snippet}
{#snippet sn4_2()}<C19 />{/snippet}
<i id="m1.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
