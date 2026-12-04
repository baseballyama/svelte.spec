<script>
	import { getContext } from 'svelte';
	console.log('got 1.0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
