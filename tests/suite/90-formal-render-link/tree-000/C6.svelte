<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.0.0.0.1.0 0 ' + String(getContext('b')));
	setContext('b', 1);
	setContext('c', 6);
	$effect(() => {
		console.log('run 0.0.0.0.1.0 3');
		return () => console.log('teardown 0.0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.0.1.0') !== null));
	});
</script>

<i id="m0.0.0.0.1.0"></i>
