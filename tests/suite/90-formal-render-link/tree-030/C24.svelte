<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 2.0.0.1.1.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.0.0.1.1.0 1');
		return () => console.log('teardown 2.0.0.1.1.0 1 ' + (document.getElementById('m2.0.0.1.1.0') !== null));
	});
</script>

<i id="m2.0.0.1.1.0"></i>
