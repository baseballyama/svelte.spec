<script>
	import { getContext, hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.1.0.2 0');
		return () => console.log('teardown 1.1.0.2 0 ' + (document.getElementById('m1.1.0.2') !== null));
	});
	console.log('got 1.1.0.2 1 ' + String(getContext('c')));
	console.log('had 1.1.0.2 2 ' + hasContext('a'));
	console.log('got 1.1.0.2 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.1.0.2 4');
		return () => console.log('teardown 1.1.0.2 4 ' + (document.getElementById('m1.1.0.2') !== null));
	});
</script>

<i id="m1.1.0.2"></i>
