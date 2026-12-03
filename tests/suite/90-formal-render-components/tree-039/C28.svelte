<script>
	import { getContext } from 'svelte';
	console.log('got 2.0.1.0.0.0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 2.0.1.0.0.0 1');
		return () => console.log('teardown 2.0.1.0.0.0 1 ' + (document.getElementById('m2.0.1.0.0.0') !== null));
	});
</script>

<i id="m2.0.1.0.0.0"></i>
