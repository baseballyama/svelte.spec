<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0.0.1 0');
		return () => console.log('teardown 2.1.0.0.1 0 ' + (document.getElementById('m2.1.0.0.1') !== null));
	});
	console.log('got 2.1.0.0.1 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 2.1.0.0.1 2');
	});
	onMount(() => {
		console.log('run 2.1.0.0.1 3');
		return () => console.log('teardown 2.1.0.0.1 3 ' + (document.getElementById('m2.1.0.0.1') !== null));
	});
</script>

<i id="m2.1.0.0.1"></i>
