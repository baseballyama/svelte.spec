<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.1.1.0.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.1.1.0.0 1');
		return () => console.log('teardown 1.1.1.0.0 1 ' + (document.getElementById('m1.1.1.0.0') !== null));
	});
	console.log('init 1.1.1.0.0 2');
	console.log('got 1.1.1.0.0 3 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1.1.0.0 4');
		return () => console.log('teardown 1.1.1.0.0 4 ' + (document.getElementById('m1.1.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.1.1.0.0 5');
		return () => console.log('teardown 1.1.1.0.0 5 ' + (document.getElementById('m1.1.1.0.0') !== null));
	});
</script>

<i id="m1.1.1.0.0"></i>
