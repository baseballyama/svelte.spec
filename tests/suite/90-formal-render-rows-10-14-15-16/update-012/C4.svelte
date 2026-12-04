<script>
	import { getContext, hasContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0.0.1 0');
		return () => console.log('teardown 0.0.0.0.0.1 0 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
	console.log('init 0.0.0.0.0.1 1');
	console.log('had 0.0.0.0.0.1 2 ' + hasContext('a'));
	console.log('init 0.0.0.0.0.1 3');
	console.log('got 0.0.0.0.0.1 4 ' + String(getContext('c')));
</script>

<i id="m0.0.0.0.0.1"></i>
