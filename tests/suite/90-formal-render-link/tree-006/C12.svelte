<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.0.0.0 0 ' + (document.getElementById('m0.2.0.0.0') !== null)));
	console.log('got 0.2.0.0.0 1 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.2.0.0.0 2 ' + (document.getElementById('m0.2.0.0.0') !== null)));
</script>

<i id="m0.2.0.0.0"></i>
