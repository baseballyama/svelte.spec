<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.0.1.1 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.0.1.1 1');
	});
	onMount(() => {
		console.log('run 0.0.0.1.1 2');
		return () => console.log('teardown 0.0.0.1.1 2 ' + (document.getElementById('m0.0.0.1.1') !== null));
	});
</script>

<i id="m0.0.0.1.1"></i>
