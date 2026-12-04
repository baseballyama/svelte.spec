<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0.0.0 0 ' + (document.getElementById('m0.0.0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0') !== null)));
	console.log('got 0.0.0.0.0 3 ' + String(getContext('a')));
</script>

<i id="m0.0.0.0.0"></i>
