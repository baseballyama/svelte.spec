<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('had 1 0 ' + hasContext('c'));
	console.log('got 1 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1 2');
		return () => console.log('teardown 1 2 ' + (document.getElementById('m1') !== null));
	});
	$effect(() => {
		console.log('run 1 3');
		return () => console.log('teardown 1 3 ' + (document.getElementById('m1') !== null));
	});
</script>

<i id="m1"></i>
