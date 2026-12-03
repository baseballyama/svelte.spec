<script>
	import { getAllContexts, onDestroy } from 'svelte';
	console.log('keys 1.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1.0.0.1 1');
	});
	onDestroy(() => console.log('teardown 1.0.0.1 2 ' + (document.getElementById('m1.0.0.1') !== null)));
</script>

<i id="m1.0.0.1"></i>
