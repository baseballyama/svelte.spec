<script>
	import { getContext } from 'svelte';
	console.log('got 0.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	console.log('init 0.0 2');
</script>

<i id="m0.0"></i>
