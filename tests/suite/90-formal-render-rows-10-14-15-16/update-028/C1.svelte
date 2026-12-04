<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	import C2 from './C2.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	$effect(() => {
		console.log('run 0 1');
	});
	console.log('keys 0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0 3');
		return () => console.log('teardown 0 3 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
<C2 />
