<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.2 0');
		return () => console.log('teardown 0.0.2 0 ' + (document.getElementById('m0.0.2') !== null));
	});
	$effect(() => {
		console.log('run 0.0.2 1');
		return () => console.log('teardown 0.0.2 1 ' + (document.getElementById('m0.0.2') !== null));
	});
	console.log('got 0.0.2 2 ' + String(getContext('b')));
	console.log('got 0.0.2 3 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.0.2 4');
	});
	onMount(() => {
		console.log('run 0.0.2 5');
		return () => console.log('teardown 0.0.2 5 ' + (document.getElementById('m0.0.2') !== null));
	});
</script>

<i id="m0.0.2"></i>
