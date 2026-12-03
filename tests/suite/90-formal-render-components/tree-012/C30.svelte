<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 1.1.1 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 1.1.1 1');
		return () => console.log('teardown 1.1.1 1 ' + (document.getElementById('m1.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.1.1 2');
	});
	onMount(() => {
		console.log('run 1.1.1 3');
		return () => console.log('teardown 1.1.1 3 ' + (document.getElementById('m1.1.1') !== null));
	});
	onMount(() => {
		console.log('run 1.1.1 4');
		return () => console.log('teardown 1.1.1 4 ' + (document.getElementById('m1.1.1') !== null));
	});
</script>

<i id="m1.1.1"></i>
