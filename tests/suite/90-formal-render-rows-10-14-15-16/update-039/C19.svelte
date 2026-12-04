<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 1.1.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 1 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
	console.log('keys 1.1.1.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1.1.1.0.0 3');
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 4 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
</script>

<i id="m1.1.1.1.0.0"></i>
