<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('init 2.2.0.1 0');
	$effect.pre(() => {
		console.log('init 2.2.0.1 1');
	});
	$effect(() => {
		console.log('run 2.2.0.1 2');
		return () => console.log('teardown 2.2.0.1 2 ' + (document.getElementById('m2.2.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 2.2.0.1 3 ' + (document.getElementById('m2.2.0.1') !== null)));
	console.log('got 2.2.0.1 4 ' + String(getContext('a')));
</script>

<i id="m2.2.0.1"></i>
