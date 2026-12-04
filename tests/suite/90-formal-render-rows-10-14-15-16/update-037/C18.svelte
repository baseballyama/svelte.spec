<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 2);
	console.log('got 1.1.0.0.0.1 1 ' + String(getContext('b')));
	console.log('init 1.1.0.0.0.1 2');
	$effect(() => {
		console.log('run 1.1.0.0.0.1 3');
		return () => console.log('teardown 1.1.0.0.0.1 3 ' + (document.getElementById('m1.1.0.0.0.1') !== null));
	});
</script>

<i id="m1.1.0.0.0.1"></i>
