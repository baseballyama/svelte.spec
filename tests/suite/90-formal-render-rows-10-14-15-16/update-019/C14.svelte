<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('a', 8);
	onDestroy(() => console.log('teardown 1.1.1.1 1 ' + (document.getElementById('m1.1.1.1') !== null)));
	console.log('got 1.1.1.1 2 ' + String(getContext('b')));
</script>

<i id="m1.1.1.1"></i>
