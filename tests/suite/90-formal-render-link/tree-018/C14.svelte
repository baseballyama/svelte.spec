<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.1.0.1.0.2 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.1.0.1.0.2 1 ' + (document.getElementById('m1.1.0.1.0.2') !== null)));
</script>

<i id="m1.1.0.1.0.2"></i>
