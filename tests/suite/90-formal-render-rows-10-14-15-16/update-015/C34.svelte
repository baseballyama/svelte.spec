<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.0.0 0');
		return () => console.log('teardown 2.0.0.0.0 0 ' + (document.getElementById('m2.0.0.0.0') !== null));
	});
	console.log('got 2.0.0.0.0 1 ' + String(getContext('a')));
	console.log('got 2.0.0.0.0 2 ' + String(getContext('a')));
</script>

<i id="m2.0.0.0.0"></i>
