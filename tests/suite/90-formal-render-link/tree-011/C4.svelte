<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.0.0.0 1 ' + (document.getElementById('m1.0.0.0') !== null)));
</script>

<i id="m1.0.0.0"></i>
