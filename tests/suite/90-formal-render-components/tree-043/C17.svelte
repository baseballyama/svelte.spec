<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.0.1.2.1 0 ' + String(getContext('c')));
	console.log('init 1.0.1.2.1 1');
	onMount(() => {
		console.log('run 1.0.1.2.1 2');
	});
	$effect.pre(() => {
		console.log('init 1.0.1.2.1 3');
	});
	$effect(() => {
		console.log('run 1.0.1.2.1 4');
		return () => console.log('teardown 1.0.1.2.1 4 ' + (document.getElementById('m1.0.1.2.1') !== null));
	});
</script>

<i id="m1.0.1.2.1"></i>
