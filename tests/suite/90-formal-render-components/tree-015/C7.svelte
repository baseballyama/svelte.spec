<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('got 2.1.0.0.0 0 ' + String(getContext('a')));
	console.log('got 2.1.0.0.0 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 2.1.0.0.0 2');
	});
	onMount(() => {
		console.log('run 2.1.0.0.0 3');
	});
	onDestroy(() => console.log('teardown 2.1.0.0.0 4 ' + (document.getElementById('m2.1.0.0.0') !== null)));
</script>

<i id="m2.1.0.0.0"></i>
