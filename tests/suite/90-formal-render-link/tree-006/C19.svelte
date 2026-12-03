<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	$effect(() => {
		console.log('run 1.1.1 0');
		return () => console.log('teardown 1.1.1 0 ' + (document.getElementById('m1.1.1') !== null));
	});
	console.log('got 1.1.1 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1.1 2');
	});
	console.log('keys 1.1.1 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.1.1 4 ' + (document.getElementById('m1.1.1') !== null)));
</script>

<i id="m1.1.1"></i>
<C20 />
<C21 />
