<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.2.1.0.0.1 0 ' + (document.getElementById('m2.2.1.0.0.1') !== null)));
	$effect.pre(() => {
		console.log('init 2.2.1.0.0.1 1');
	});
	console.log('got 2.2.1.0.0.1 2 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 2.2.1.0.0.1 3');
		return () => console.log('teardown 2.2.1.0.0.1 3 ' + (document.getElementById('m2.2.1.0.0.1') !== null));
	});
</script>

<i id="m2.2.1.0.0.1"></i>
