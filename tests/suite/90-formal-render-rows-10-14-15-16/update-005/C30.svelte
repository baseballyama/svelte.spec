<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('got 2.1.1.2.1.0 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 2.1.1.2.1.0 1 ' + (document.getElementById('m2.1.1.2.1.0') !== null)));
	console.log('init 2.1.1.2.1.0 2');
	onMount(() => {
		console.log('run 2.1.1.2.1.0 3');
	});
	console.log('init 2.1.1.2.1.0 4');
	onDestroy(() => console.log('teardown 2.1.1.2.1.0 5 ' + (document.getElementById('m2.1.1.2.1.0') !== null)));
</script>

<i id="m2.1.1.2.1.0"></i>
