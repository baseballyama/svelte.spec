<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('init 0.0 0');
	console.log('got 0.0 1 ' + String(getContext('b')));
	setContext('c', 2);
	console.log('init 0.0 3');
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
