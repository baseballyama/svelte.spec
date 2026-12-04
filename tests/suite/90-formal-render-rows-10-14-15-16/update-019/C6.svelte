<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 1.0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.1.1 1');
		return () => console.log('teardown 1.0.0.1.1 1 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.0.1.1 2 ' + (document.getElementById('m1.0.0.1.1') !== null)));
</script>

<i id="m1.0.0.1.1"></i>
