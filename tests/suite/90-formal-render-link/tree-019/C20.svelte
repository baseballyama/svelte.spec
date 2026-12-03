<script>
	import { onDestroy, setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.2.0.2.0.1 0');
	});
	console.log('init 1.2.0.2.0.1 1');
	setContext('a', 4);
	setContext('a', 9);
	setContext('b', 3);
	onDestroy(() => console.log('teardown 1.2.0.2.0.1 5 ' + (document.getElementById('m1.2.0.2.0.1') !== null)));
</script>

<i id="m1.2.0.2.0.1"></i>
