<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	console.log('got 2.0.0.2 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 2.0.0.2 1 ' + (document.getElementById('m2.0.0.2') !== null)));
	$effect.pre(() => {
		console.log('init 2.0.0.2 2');
	});
	console.log('keys 2.0.0.2 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.0.0.2 4');
		return () => console.log('teardown 2.0.0.2 4 ' + (document.getElementById('m2.0.0.2') !== null));
	});
</script>

<i id="m2.0.0.2"></i>
