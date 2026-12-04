<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 2.1.1.2.0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.1.1.2.0 1 ' + (document.getElementById('m2.1.1.2.0') !== null)));
	$effect.pre(() => {
		console.log('init 2.1.1.2.0 2');
	});
	console.log('keys 2.1.1.2.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1.1.2.0"></i>
