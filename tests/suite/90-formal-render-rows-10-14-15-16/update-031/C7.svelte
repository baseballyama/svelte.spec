<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('init 1.0.0.0.0.0 0');
	$effect.pre(() => {
		console.log('init 1.0.0.0.0.0 1');
	});
	setContext('b', 5);
	onDestroy(() => console.log('teardown 1.0.0.0.0.0 3 ' + (document.getElementById('m1.0.0.0.0.0') !== null)));
	console.log('had 1.0.0.0.0.0 4 ' + hasContext('c'));
	$effect(() => {
		console.log('run 1.0.0.0.0.0 5');
		return () => console.log('teardown 1.0.0.0.0.0 5 ' + (document.getElementById('m1.0.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0.0"></i>
