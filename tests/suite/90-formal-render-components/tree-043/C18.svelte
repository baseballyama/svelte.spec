<script>
	import { getContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.1 2');
	});
	console.log('got 1.1 3 ' + String(getContext('a')));
</script>

<i id="m1.1"></i>
