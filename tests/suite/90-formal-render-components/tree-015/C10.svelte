<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 2.1.1.0.0 0 ' + String(getContext('b')));
	console.log('got 2.1.1.0.0 1 ' + String(getContext('c')));
	console.log('got 2.1.1.0.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1.1.0.0 3');
	});
	onMount(() => {
		console.log('run 2.1.1.0.0 4');
		return () => console.log('teardown 2.1.1.0.0 4 ' + (document.getElementById('m2.1.1.0.0') !== null));
	});
</script>

<i id="m2.1.1.0.0"></i>
