<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.1 0');
		return () => console.log('teardown 1.0.0.1 0 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.1 1');
	});
	console.log('got 1.0.0.1 2 ' + String(getContext('c')));
</script>

<i id="m1.0.0.1"></i>
