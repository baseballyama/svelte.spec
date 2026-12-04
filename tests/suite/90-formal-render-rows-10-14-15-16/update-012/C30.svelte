<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.0.1.2 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.0.1.2 1 ' + (document.getElementById('m1.0.1.2') !== null)));
	onDestroy(() => console.log('teardown 1.0.1.2 2 ' + (document.getElementById('m1.0.1.2') !== null)));
</script>

<i id="m1.0.1.2"></i>
