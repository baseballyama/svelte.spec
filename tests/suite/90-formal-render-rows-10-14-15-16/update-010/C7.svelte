<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0 0');
		return () => console.log('teardown 0.1.0.0 0 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	console.log('got 0.1.0.0 1 ' + String(getContext('b')));
	console.log('got 0.1.0.0 2 ' + String(getContext('a')));
	console.log('init 0.1.0.0 3');
</script>

<i id="m0.1.0.0"></i>
