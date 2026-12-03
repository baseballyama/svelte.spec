<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null)));
	console.log('got 2 1 ' + String(getContext('c')));
	console.log('keys 2 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2"></i>
