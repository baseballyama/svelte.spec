<script>
	import { getAllContexts, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0 0 ' + (document.getElementById('m1.0.0.0') !== null)));
	console.log('keys 1.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0.0"></i>
