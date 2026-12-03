<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.1.0.1 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.1.0.1 1');
	});
	console.log('got 1.1.0.1 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.1.0.1 3');
		return () => console.log('teardown 1.1.0.1 3 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

<i id="m1.1.0.1"></i>
