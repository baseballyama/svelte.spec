<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.1.0.1.1.1 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.1.0.1.1.1 1');
	});
	$effect.pre(() => {
		console.log('init 1.1.0.1.1.1 2');
	});
	console.log('got 1.1.0.1.1.1 3 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.1.0.1.1.1 4');
		return () => console.log('teardown 1.1.0.1.1.1 4 ' + (document.getElementById('m1.1.0.1.1.1') !== null));
	});
</script>

<i id="m1.1.0.1.1.1"></i>
