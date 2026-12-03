<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('got 0.1.1.0.0 0 ' + String(getContext('c')));
	console.log('init 0.1.1.0.0 1');
	onDestroy(() => console.log('teardown 0.1.1.0.0 2 ' + (document.getElementById('m0.1.1.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.1.1.0.0 3 ' + (document.getElementById('m0.1.1.0.0') !== null)));
	onMount(() => {
		console.log('run 0.1.1.0.0 4');
	});
</script>

<i id="m0.1.1.0.0"></i>
