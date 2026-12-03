<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('a', 1);
	onDestroy(() => console.log('teardown 1.0.1.0 1 ' + (document.getElementById('m1.0.1.0') !== null)));
	console.log('got 1.0.1.0 2 ' + String(getContext('c')));
	console.log('got 1.0.1.0 3 ' + String(getContext('b')));
</script>

<i id="m1.0.1.0"></i>
