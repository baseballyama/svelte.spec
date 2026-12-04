<script>
	import { getAllContexts, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.1.1.2.1.2 0 ' + (document.getElementById('m2.1.1.2.1.2') !== null)));
	console.log('keys 2.1.1.2.1.2 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.1.1.2.1.2 2 ' + (document.getElementById('m2.1.1.2.1.2') !== null)));
</script>

<i id="m2.1.1.2.1.2"></i>
