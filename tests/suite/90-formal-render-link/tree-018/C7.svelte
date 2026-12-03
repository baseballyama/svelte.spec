<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 1.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.1.0 1');
	});
	console.log('init 1.0.0.1.0 2');
	onDestroy(() => console.log('teardown 1.0.0.1.0 3 ' + (document.getElementById('m1.0.0.1.0') !== null)));
</script>

<i id="m1.0.0.1.0"></i>
