<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('b', 4);
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
	console.log('got 0.0.0.0 2 ' + String(getContext('a')));
</script>

<i id="m0.0.0.0"></i>
