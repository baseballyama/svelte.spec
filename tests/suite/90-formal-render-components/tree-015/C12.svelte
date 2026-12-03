<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.1.0.2 0');
	});
	console.log('got 2.1.1.0.2 1 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 2.1.1.0.2 2 ' + (document.getElementById('m2.1.1.0.2') !== null)));
	console.log('got 2.1.1.0.2 3 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1.1.0.2 4');
		return () => console.log('teardown 2.1.1.0.2 4 ' + (document.getElementById('m2.1.1.0.2') !== null));
	});
</script>

<i id="m2.1.1.0.2"></i>
