<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 7);
	$effect.pre(() => {
		console.log('init 2.0.1.0.1.0 1');
	});
	onMount(() => {
		console.log('run 2.0.1.0.1.0 2');
		return () => console.log('teardown 2.0.1.0.1.0 2 ' + (document.getElementById('m2.0.1.0.1.0') !== null));
	});
	$effect(() => {
		console.log('run 2.0.1.0.1.0 3');
		return () => console.log('teardown 2.0.1.0.1.0 3 ' + (document.getElementById('m2.0.1.0.1.0') !== null));
	});
</script>

<i id="m2.0.1.0.1.0"></i>
