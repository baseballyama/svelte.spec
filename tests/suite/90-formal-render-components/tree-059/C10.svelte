<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.0.2.0 0 ' + String(getContext('b')));
	console.log('got 0.0.2.0 1 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.2.0 2 ' + (document.getElementById('m0.0.2.0') !== null)));
	console.log('got 0.0.2.0 3 ' + String(getContext('a')));
</script>

<i id="m0.0.2.0"></i>
