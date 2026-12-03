<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0 0');
	});
	onDestroy(() => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null)));
	setContext('c', 2);
	console.log('had 2.0 3 ' + hasContext('c'));
	$effect(() => {
		console.log('run 2.0 4');
	});
	$effect(() => {
		console.log('run 2.0 5');
		return () => console.log('teardown 2.0 5 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
