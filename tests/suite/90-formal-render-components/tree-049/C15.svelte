<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('c', 4);
	setContext('b', 8);
	onDestroy(() => console.log('teardown 1.1.0.0.0.0 2 ' + (document.getElementById('m1.1.0.0.0.0') !== null)));
</script>

<i id="m1.1.0.0.0.0"></i>
