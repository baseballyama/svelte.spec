<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.1 0');
	});
	onDestroy(() => console.log('teardown 0.1.0.0.1 1 ' + (document.getElementById('m0.1.0.0.1') !== null)));
	console.log('got 0.1.0.0.1 2 ' + String(getContext('b')));
	console.log('got 0.1.0.0.1 3 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.1.0.0.1 4 ' + (document.getElementById('m0.1.0.0.1') !== null)));
	onDestroy(() => console.log('teardown 0.1.0.0.1 5 ' + (document.getElementById('m0.1.0.0.1') !== null)));
</script>

<i id="m0.1.0.0.1"></i>
