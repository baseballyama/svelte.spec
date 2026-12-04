<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0.1 0 ' + (document.getElementById('m0.0.0.1') !== null)));
	setContext('c', 7);
	setContext('c', 2);
	setContext('b', 7);
	setContext('b', 3);
	onDestroy(() => console.log('teardown 0.0.0.1 5 ' + (document.getElementById('m0.0.0.1') !== null)));
</script>

<i id="m0.0.0.1"></i>
