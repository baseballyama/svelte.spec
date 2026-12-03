<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('init 0.0.0 0');
	onMount(() => {
		console.log('run 0.0.0 1');
	});
	console.log('got 0.0.0 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null)));
</script>

<i id="m0.0.0"></i>
