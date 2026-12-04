<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1 0');
	});
	onMount(() => {
		console.log('run 1.0.1 1');
	});
	setContext('a', 5);
	onDestroy(() => console.log('teardown 1.0.1 3 ' + (document.getElementById('m1.0.1') !== null)));
</script>

<i id="m1.0.1"></i>
