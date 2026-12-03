<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.0.1.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.1.1 1 ' + (document.getElementById('m0.0.1.1') !== null)));
	setContext('b', 4);
</script>

<i id="m0.0.1.1"></i>
