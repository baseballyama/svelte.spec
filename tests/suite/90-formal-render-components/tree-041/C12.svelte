<script>
	import { getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1.0.1 0');
	});
	onMount(() => {
		console.log('run 1.0.1.0.1 1');
		return () => console.log('teardown 1.0.1.0.1 1 ' + (document.getElementById('m1.0.1.0.1') !== null));
	});
	console.log('got 1.0.1.0.1 2 ' + String(getContext('c')));
	console.log('got 1.0.1.0.1 3 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0.1.0.1 4');
		return () => console.log('teardown 1.0.1.0.1 4 ' + (document.getElementById('m1.0.1.0.1') !== null));
	});
</script>

<i id="m1.0.1.0.1"></i>
