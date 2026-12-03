<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.1.2 0 ' + (document.getElementById('m1.0.1.2') !== null)));
	$effect.pre(() => {
		console.log('init 1.0.1.2 1');
	});
	setContext('a', 8);
	onMount(() => {
		console.log('run 1.0.1.2 3');
		return () => console.log('teardown 1.0.1.2 3 ' + (document.getElementById('m1.0.1.2') !== null));
	});
	console.log('init 1.0.1.2 4');
</script>

<i id="m1.0.1.2"></i>
