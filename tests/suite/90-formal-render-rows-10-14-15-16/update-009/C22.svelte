<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2 0');
	});
	$effect(() => {
		console.log('run 2 1');
		return () => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null));
	});
	console.log('got 2 2 ' + String(getContext('b')));
</script>

<i id="m2"></i>
