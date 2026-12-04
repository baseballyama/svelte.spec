<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0.1 0 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	console.log('got 1.0.0.0.1 1 ' + String(getContext('b')));
	console.log('init 1.0.0.0.1 2');
</script>

<i id="m1.0.0.0.1"></i>
