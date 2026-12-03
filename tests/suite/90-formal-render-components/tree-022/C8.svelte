<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2 0');
	});
	$effect(() => {
		console.log('run 2 1');
		return () => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null));
	});
	onDestroy(() => console.log('teardown 2 2 ' + (document.getElementById('m2') !== null)));
	console.log('had 2 3 ' + hasContext('c'));
	console.log('got 2 4 ' + String(getContext('c')));
</script>

<i id="m2"></i>
