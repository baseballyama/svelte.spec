<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 1.1.0.1.0 0 ' + String(getContext('c')));
	console.log('got 1.1.0.1.0 1 ' + String(getContext('b')));
	setContext('b', 7);
	$effect(() => {
		console.log('run 1.1.0.1.0 3');
		return () => console.log('teardown 1.1.0.1.0 3 ' + (document.getElementById('m1.1.0.1.0') !== null));
	});
</script>

<i id="m1.1.0.1.0"></i>
