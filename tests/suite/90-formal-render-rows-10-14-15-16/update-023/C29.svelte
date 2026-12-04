<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('init 2.1.1.0.1 0');
	$effect(() => {
		console.log('run 2.1.1.0.1 1');
		return () => console.log('teardown 2.1.1.0.1 1 ' + (document.getElementById('m2.1.1.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.1.1.0.1 2');
	});
	console.log('keys 2.1.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.1.1.0.1 4 ' + (document.getElementById('m2.1.1.0.1') !== null)));
</script>

<i id="m2.1.1.0.1"></i>
