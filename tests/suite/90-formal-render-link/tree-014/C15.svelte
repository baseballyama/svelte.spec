<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 2.0.0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.0.0.0.0.0 1 ' + (document.getElementById('m2.0.0.0.0.0') !== null)));
</script>

<i id="m2.0.0.0.0.0"></i>
