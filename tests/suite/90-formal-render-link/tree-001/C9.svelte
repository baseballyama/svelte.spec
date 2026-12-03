<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.1.0.0.2 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.1.0.0.2 1');
	});
	console.log('got 0.1.0.0.2 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.1.0.0.2 3');
		return () => console.log('teardown 0.1.0.0.2 3 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
</script>

<i id="m0.1.0.0.2"></i>
