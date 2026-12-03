<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('keys 1.1.1.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.1.1.0.1.1 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1.1.0.1.1 2');
		return () => console.log('teardown 1.1.1.0.1.1 2 ' + (document.getElementById('m1.1.1.0.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.1.1.0.1.1 3');
	});
</script>

<i id="m1.1.1.0.1.1"></i>
