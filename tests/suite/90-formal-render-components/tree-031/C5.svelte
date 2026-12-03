<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.1.0 0 ' + (document.getElementById('m1.0.0.1.0') !== null)));
	console.log('got 1.0.0.1.0 1 ' + String(getContext('a')));
</script>

<i id="m1.0.0.1.0"></i>
