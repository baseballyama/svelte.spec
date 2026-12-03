<script>
	import { getAllContexts, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.0.0.1 0 ' + (document.getElementById('m0.2.0.0.1') !== null)));
	console.log('keys 0.2.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.0.0.1"></i>
