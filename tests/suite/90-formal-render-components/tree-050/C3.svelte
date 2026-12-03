<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0 0 ' + (document.getElementById('m1.0.0') !== null)));
	console.log('init 1.0.0 1');
	setContext('a', 4);
	onMount(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
</script>

<i id="m1.0.0"></i>
