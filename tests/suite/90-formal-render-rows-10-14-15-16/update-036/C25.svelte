<script>
	import { getContext, onMount } from 'svelte';
	console.log('init 2.0.0.0.1 0');
	onMount(() => {
		console.log('run 2.0.0.0.1 1');
	});
	$effect(() => {
		console.log('run 2.0.0.0.1 2');
		return () => console.log('teardown 2.0.0.0.1 2 ' + (document.getElementById('m2.0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 2.0.0.0.1 3');
	});
	console.log('got 2.0.0.0.1 4 ' + String(getContext('a')));
</script>

<i id="m2.0.0.0.1"></i>
