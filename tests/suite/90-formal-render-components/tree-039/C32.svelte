<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	console.log('keys 2.0.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.1.1.0.0 1');
	});
	$effect.pre(() => {
		console.log('init 2.0.1.1.0.0 2');
	});
	onDestroy(() => console.log('teardown 2.0.1.1.0.0 3 ' + (document.getElementById('m2.0.1.1.0.0') !== null)));
	onDestroy(() => console.log('teardown 2.0.1.1.0.0 4 ' + (document.getElementById('m2.0.1.1.0.0') !== null)));
</script>

<i id="m2.0.1.1.0.0"></i>
