<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 1.1.0 0');
	});
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.1.0 2 ' + (document.getElementById('m1.1.0') !== null)));
</script>

<i id="m1.1.0"></i>
{#if st.s1 === 0}<C7 />{/if}
<C8 />
