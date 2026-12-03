<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('had 1.1.0.1.1 0 ' + hasContext('b'));
	console.log('got 1.1.0.1.1 1 ' + String(getContext('c')));
	console.log('got 1.1.0.1.1 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1.0.1.1 3');
		return () => console.log('teardown 1.1.0.1.1 3 ' + (document.getElementById('m1.1.0.1.1') !== null));
	});
	console.log('got 1.1.0.1.1 4 ' + String(getContext('b')));
</script>

<i id="m1.1.0.1.1"></i>
