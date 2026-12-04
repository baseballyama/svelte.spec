<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 0.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.1.1.0.0 1');
	onDestroy(() => console.log('teardown 0.1.1.0.0 2 ' + (document.getElementById('m0.1.1.0.0') !== null)));
</script>

<i id="m0.1.1.0.0"></i>
