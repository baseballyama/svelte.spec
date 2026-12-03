<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	console.log('keys 1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1.1.0 1');
	});
	onMount(() => {
		console.log('run 1.1.0 2');
	});
	console.log('got 1.1.0 3 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.1.0 4 ' + (document.getElementById('m1.1.0') !== null)));
</script>

<i id="m1.1.0"></i>
