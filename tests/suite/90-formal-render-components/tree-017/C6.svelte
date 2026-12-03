<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1 0');
	});
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	console.log('got 1.1 2 ' + String(getContext('a')));
	console.log('init 1.1 3');
</script>

<i id="m1.1"></i>
