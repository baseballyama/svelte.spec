<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('init 2.1.0.0.0 0');
	onDestroy(() => console.log('teardown 2.1.0.0.0 1 ' + (document.getElementById('m2.1.0.0.0') !== null)));
	console.log('got 2.1.0.0.0 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.1.0.0.0 3');
	});
	onDestroy(() => console.log('teardown 2.1.0.0.0 4 ' + (document.getElementById('m2.1.0.0.0') !== null)));
</script>

<i id="m2.1.0.0.0"></i>
