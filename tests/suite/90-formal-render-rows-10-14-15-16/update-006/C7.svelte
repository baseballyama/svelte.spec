<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 0.0.1.0.1 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.1.0.1 1');
	});
	console.log('got 0.0.1.0.1 2 ' + String(getContext('a')));
	console.log('had 0.0.1.0.1 3 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.0.1.0.1 4');
		return () => console.log('teardown 0.0.1.0.1 4 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
</script>

<i id="m0.0.1.0.1"></i>
