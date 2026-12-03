<script>
	import { getContext } from 'svelte';
	console.log('got 2.0.0.2 0 ' + String(getContext('a')));
	console.log('got 2.0.0.2 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.0.0.2 2');
		return () => console.log('teardown 2.0.0.2 2 ' + (document.getElementById('m2.0.0.2') !== null));
	});
</script>

<i id="m2.0.0.2"></i>
