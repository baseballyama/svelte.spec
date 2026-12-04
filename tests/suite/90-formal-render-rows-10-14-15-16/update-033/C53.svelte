<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 2.0.0.2 0 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 2.0.0.2 1');
	});
	onMount(() => {
		console.log('run 2.0.0.2 2');
		return () => console.log('teardown 2.0.0.2 2 ' + (document.getElementById('m2.0.0.2') !== null));
	});
</script>

<i id="m2.0.0.2"></i>
