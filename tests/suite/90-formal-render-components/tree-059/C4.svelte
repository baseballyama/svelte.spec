<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.1 0');
	});
	console.log('got 0.0.0.0.1 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0.1 2');
		return () => console.log('teardown 0.0.0.0.1 2 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.1"></i>
