<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.1.1.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.1.1.0 1');
		return () => console.log('teardown 0.0.1.1.0 1 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
	console.log('got 0.0.1.1.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.1.1.0 3');
	});
</script>

<i id="m0.0.1.1.0"></i>
