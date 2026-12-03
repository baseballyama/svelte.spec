<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 1.1.0.0 0 ' + String(getContext('b')));
	console.log('got 1.1.0.0 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.1.0.0 2');
	});
	setContext('c', 2);
	setContext('a', 1);
	$effect(() => {
		console.log('run 1.1.0.0 5');
		return () => console.log('teardown 1.1.0.0 5 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.0"></i>
