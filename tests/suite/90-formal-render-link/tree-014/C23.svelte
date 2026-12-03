<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 2.1.1.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 2.1.1.1 1 ' + (document.getElementById('m2.1.1.1') !== null)));
	onMount(() => {
		console.log('run 2.1.1.1 2');
		return () => console.log('teardown 2.1.1.1 2 ' + (document.getElementById('m2.1.1.1') !== null));
	});
	setContext('a', 3);
</script>

<i id="m2.1.1.1"></i>
