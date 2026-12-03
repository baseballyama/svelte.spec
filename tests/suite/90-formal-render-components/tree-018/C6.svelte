<script>
	import { getContext } from 'svelte';
	console.log('got 0.0.1.1.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.1.1.0 1');
		return () => console.log('teardown 0.0.1.1.0 1 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
</script>

<i id="m0.0.1.1.0"></i>
