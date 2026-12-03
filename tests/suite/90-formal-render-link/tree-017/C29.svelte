<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.2.0.0.0.2 0 ' + (document.getElementById('m2.2.0.0.0.2') !== null)));
	console.log('got 2.2.0.0.0.2 1 ' + String(getContext('b')));
	console.log('init 2.2.0.0.0.2 2');
	console.log('init 2.2.0.0.0.2 3');
</script>

<i id="m2.2.0.0.0.2"></i>
