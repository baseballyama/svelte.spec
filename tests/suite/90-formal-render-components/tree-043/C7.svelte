<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.2.0.0.1.1 0');
		return () => console.log('teardown 0.2.0.0.1.1 0 ' + (document.getElementById('m0.2.0.0.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.2.0.0.1.1 1');
	});
	setContext('c', 8);
	$effect.pre(() => {
		console.log('init 0.2.0.0.1.1 3');
	});
	setContext('b', 6);
	$effect(() => {
		console.log('run 0.2.0.0.1.1 5');
		return () => console.log('teardown 0.2.0.0.1.1 5 ' + (document.getElementById('m0.2.0.0.1.1') !== null));
	});
</script>

<i id="m0.2.0.0.1.1"></i>
