<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.0.0.0.0 0 ' + String(getContext('b')));
	console.log('got 0.0.0.0.0.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>
