<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('c', 7);
	console.log('got 0.1.0.1.0.0 1 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1.0.1.0.0 2 ' + (document.getElementById('m0.1.0.1.0.0') !== null)));
</script>

<i id="m0.1.0.1.0.0"></i>
