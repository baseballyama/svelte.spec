<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('b', 3);
	$effect.pre(() => {
		console.log('init 0.1.1 1');
	});
	onDestroy(() => console.log('teardown 0.1.1 2 ' + (document.getElementById('m0.1.1') !== null)));
	setContext('c', 9);
</script>

<i id="m0.1.1"></i>
