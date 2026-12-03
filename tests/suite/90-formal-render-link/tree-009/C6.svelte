<script>
	import { getAllContexts, onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.1.0.0 0');
	});
	console.log('keys 1.0.0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.0.0.1.0.0 2 ' + (document.getElementById('m1.0.0.1.0.0') !== null)));
</script>

<i id="m1.0.0.1.0.0"></i>
