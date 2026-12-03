<script>
	import { hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	$effect.pre(() => {
		console.log('init 0.1.1 0');
	});
	onDestroy(() => console.log('teardown 0.1.1 1 ' + (document.getElementById('m0.1.1') !== null)));
	$effect.pre(() => {
		console.log('init 0.1.1 2');
	});
	console.log('had 0.1.1 3 ' + hasContext('a'));
	$effect(() => {
		console.log('run 0.1.1 4');
	});
</script>

<i id="m0.1.1"></i>
{#if st.s4 === 0}<C11 />{/if}
{#if st.s5 === 0}<C12 />{/if}
