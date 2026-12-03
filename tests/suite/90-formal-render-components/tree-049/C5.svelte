<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('c', 3);
	onDestroy(() => console.log('teardown 1.0.0.0.0 1 ' + (document.getElementById('m1.0.0.0.0') !== null)));
	console.log('got 1.0.0.0.0 2 ' + String(getContext('a')));
	setContext('b', 8);
</script>

<i id="m1.0.0.0.0"></i>
