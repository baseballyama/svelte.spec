<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.2.1.0.0.1 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.2.1.0.0.1 1');
	});
	onMount(() => {
		console.log('run 1.2.1.0.0.1 2');
		return () => console.log('teardown 1.2.1.0.0.1 2 ' + (document.getElementById('m1.2.1.0.0.1') !== null));
	});
</script>

<i id="m1.2.1.0.0.1"></i>
