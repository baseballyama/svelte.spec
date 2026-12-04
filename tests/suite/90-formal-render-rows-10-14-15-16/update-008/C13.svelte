<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.0.1.0.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.0.1.0.1 1 ' + (document.getElementById('m1.0.1.0.1') !== null)));
	console.log('got 1.0.1.0.1 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.0.1.0.1 3 ' + (document.getElementById('m1.0.1.0.1') !== null)));
</script>

<i id="m1.0.1.0.1"></i>
