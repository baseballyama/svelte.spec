<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.1.0.0 0');
	});
	console.log('got 1.1.0.1.0.0 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.1.0.1.0.0 2');
		return () => console.log('teardown 1.1.0.1.0.0 2 ' + (document.getElementById('m1.1.0.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.1.0.0"></i>
