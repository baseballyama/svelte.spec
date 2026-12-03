<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import C17 from './C17.svelte';
	$effect(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	console.log('keys 1.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0 2');
	});
	console.log('got 1.0 3 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0 4');
		return () => console.log('teardown 1.0 4 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
<C17 />
