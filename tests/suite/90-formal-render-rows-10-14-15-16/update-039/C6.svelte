<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.1.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.1.0 1');
		return () => console.log('teardown 0.1.0 1 ' + (document.getElementById('m0.1.0') !== null));
	});
	console.log('got 0.1.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.0 3');
	});
	console.log('init 0.1.0 4');
	onMount(() => {
		console.log('run 0.1.0 5');
		return () => console.log('teardown 0.1.0 5 ' + (document.getElementById('m0.1.0') !== null));
	});
</script>

<i id="m0.1.0"></i>
