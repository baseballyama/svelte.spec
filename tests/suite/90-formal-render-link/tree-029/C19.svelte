<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.1.0.0 0 ' + (document.getElementById('m1.0.0.1.0.0') !== null)));
	onMount(() => {
		console.log('run 1.0.0.1.0.0 1');
	});
	console.log('keys 1.0.0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.0.0.1.0.0 3 ' + (document.getElementById('m1.0.0.1.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 1.0.0.1.0.0 4');
	});
	onDestroy(() => console.log('teardown 1.0.0.1.0.0 5 ' + (document.getElementById('m1.0.0.1.0.0') !== null)));
</script>

<i id="m1.0.0.1.0.0"></i>
