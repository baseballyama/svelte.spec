<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
	console.log('got 1.1 1 ' + String(getContext('a')));
	setContext('b', 3);
	onMount(() => {
		console.log('run 1.1 3');
		return () => console.log('teardown 1.1 3 ' + (document.getElementById('m1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.1 4 ' + (document.getElementById('m1.1') !== null)));
	onDestroy(() => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
