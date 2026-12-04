<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 0.0.0.0.1 0 ' + String(getContext('a')));
	console.log('got 0.0.0.0.1 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.0.0.1 2');
		return () => console.log('teardown 0.0.0.0.1 2 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
	console.log('had 0.0.0.0.1 3 ' + hasContext('c'));
</script>

<i id="m0.0.0.0.1"></i>
