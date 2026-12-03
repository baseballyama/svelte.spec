<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.1.1.0.0 0 ' + String(getContext('b')));
	setContext('a', 5);
	onDestroy(() => console.log('teardown 0.1.1.0.0 2 ' + (document.getElementById('m0.1.1.0.0') !== null)));
</script>

<i id="m0.1.1.0.0"></i>
