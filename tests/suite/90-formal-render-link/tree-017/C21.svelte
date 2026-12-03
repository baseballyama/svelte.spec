<script>
	import { getContext, hasContext } from 'svelte';
	console.log('had 1.0.1.1 0 ' + hasContext('c'));
	console.log('got 1.0.1.1 1 ' + String(getContext('c')));
	console.log('got 1.0.1.1 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 1.0.1.1 3');
		return () => console.log('teardown 1.0.1.1 3 ' + (document.getElementById('m1.0.1.1') !== null));
	});
</script>

<i id="m1.0.1.1"></i>
