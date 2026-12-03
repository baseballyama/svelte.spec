<script>
	import { getContext, hasContext } from 'svelte';
	console.log('init 0.1.0.0.1 0');
	console.log('got 0.1.0.0.1 1 ' + String(getContext('b')));
	console.log('had 0.1.0.0.1 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.1.0.0.1 3');
		return () => console.log('teardown 0.1.0.0.1 3 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
</script>

<i id="m0.1.0.0.1"></i>
