<script>
	import { getAllContexts, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.2.1.0.1.1 0 ' + (document.getElementById('m1.2.1.0.1.1') !== null)));
	console.log('keys 1.2.1.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.2.1.0.1.1 2 ' + (document.getElementById('m1.2.1.0.1.1') !== null)));
	$effect(() => {
		console.log('run 1.2.1.0.1.1 3');
		return () => console.log('teardown 1.2.1.0.1.1 3 ' + (document.getElementById('m1.2.1.0.1.1') !== null));
	});
</script>

<i id="m1.2.1.0.1.1"></i>
