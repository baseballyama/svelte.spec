<script>
	import { onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.1.0.0.2 0');
	});
	console.log('init 2.1.0.0.2 1');
	onMount(() => {
		console.log('run 2.1.0.0.2 2');
		return () => console.log('teardown 2.1.0.0.2 2 ' + (document.getElementById('m2.1.0.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 2.1.0.0.2 3 ' + (document.getElementById('m2.1.0.0.2') !== null)));
	$effect(() => {
		console.log('run 2.1.0.0.2 4');
		return () => console.log('teardown 2.1.0.0.2 4 ' + (document.getElementById('m2.1.0.0.2') !== null));
	});
</script>

<i id="m2.1.0.0.2"></i>
