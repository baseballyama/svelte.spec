<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0.1.0.1 0');
	});
	onMount(() => {
		console.log('run 2.1.0.1.0.1 1');
		return () => console.log('teardown 2.1.0.1.0.1 1 ' + (document.getElementById('m2.1.0.1.0.1') !== null));
	});
	console.log('got 2.1.0.1.0.1 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1.0.1.0.1 3');
		return () => console.log('teardown 2.1.0.1.0.1 3 ' + (document.getElementById('m2.1.0.1.0.1') !== null));
	});
</script>

<i id="m2.1.0.1.0.1"></i>
