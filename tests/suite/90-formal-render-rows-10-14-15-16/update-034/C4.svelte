<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 8);
	console.log('init 1.0.0.0 1');
	$effect(() => {
		console.log('run 1.0.0.0 2');
		return () => console.log('teardown 1.0.0.0 2 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	console.log('init 1.0.0.0 3');
	console.log('got 1.0.0.0 4 ' + String(getContext('a')));
</script>

<i id="m1.0.0.0"></i>
