<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('init 0.0.0.1 0');
	setContext('b', 9);
	console.log('got 0.0.0.1 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.0.0.1 3 ' + (document.getElementById('m0.0.0.1') !== null)));
</script>

<i id="m0.0.0.1"></i>
