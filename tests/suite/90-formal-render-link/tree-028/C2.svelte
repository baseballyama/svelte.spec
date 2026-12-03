<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
	console.log('got 0.0 3 ' + String(getContext('b')));
</script>

<i id="m0.0"></i>
