<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.0.0.1 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0.1 1');
		return () => console.log('teardown 0.0.0.0.1 1 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0.1 2');
		return () => console.log('teardown 0.0.0.0.1 2 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.1"></i>
