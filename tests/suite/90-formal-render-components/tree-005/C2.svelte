<script>
	import { getContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0 0');
		return () => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	console.log('got 0.0.0.0 1 ' + String(getContext('a')));
	setContext('c', 9);
	$effect(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
