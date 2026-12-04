<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	setContext('a', 3);
	console.log('got 0.1 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.1 2');
		return () => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null));
	});
	$effect(() => {
		console.log('run 0.1 3');
	});
	$effect(() => {
		console.log('run 0.1 4');
		return () => console.log('teardown 0.1 4 ' + (document.getElementById('m0.1') !== null));
	});
</script>

{#snippet sn5_0()}<C15 />{/snippet}
{#snippet sn5_1()}<C17 />{/snippet}
{#snippet sn5_2()}<C19 />{/snippet}
<i id="m0.1"></i>
<C12>{#snippet sn4_0()}<C13 />{/snippet}{#snippet sn4_1()}<C14 />{/snippet}</C12>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
