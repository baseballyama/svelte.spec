<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.1 0 ' + (document.getElementById('m1.1.1') !== null)));
	onMount(() => {
		console.log('run 1.1.1 1');
	});
	console.log('got 1.1.1 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.1.1 3 ' + (document.getElementById('m1.1.1') !== null)));
	$effect(() => {
		console.log('run 1.1.1 4');
	});
</script>

<i id="m1.1.1"></i>
