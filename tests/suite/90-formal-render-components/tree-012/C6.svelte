<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.0.0.1.2 0 ' + String(getContext('b')));
	setContext('c', 2);
	console.log('got 0.0.0.1.2 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.0.1.2 3 ' + (document.getElementById('m0.0.0.1.2') !== null)));
</script>

<i id="m0.0.0.1.2"></i>
