<script>
	import { getContext } from 'svelte';
	console.log('got 2.1.0.0.1 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 2.1.0.0.1 1');
		return () => console.log('teardown 2.1.0.0.1 1 ' + (document.getElementById('m2.1.0.0.1') !== null));
	});
</script>

<i id="m2.1.0.0.1"></i>
