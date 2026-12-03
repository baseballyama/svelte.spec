<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('c', 1);
	console.log('got 0 1 ' + String(getContext('c')));
	console.log('got 0 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0 3 ' + (document.getElementById('m0') !== null)));
	setContext('a', 2);
</script>

<i id="m0"></i>
