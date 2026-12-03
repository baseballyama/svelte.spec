<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.0.0.0.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.0.0.0 1');
		return () => console.log('teardown 1.0.0.0.0 1 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0"></i>
