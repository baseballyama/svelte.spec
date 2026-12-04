<script>
	import { getContext } from 'svelte';
	console.log('got 2.1.0.0.0.2 0 ' + String(getContext('a')));
	console.log('init 2.1.0.0.0.2 1');
	$effect(() => {
		console.log('run 2.1.0.0.0.2 2');
		return () => console.log('teardown 2.1.0.0.0.2 2 ' + (document.getElementById('m2.1.0.0.0.2') !== null));
	});
</script>

<i id="m2.1.0.0.0.2"></i>
