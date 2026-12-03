<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('b', 6);
	onDestroy(() => console.log('teardown 0.1.0.1.0 1 ' + (document.getElementById('m0.1.0.1.0') !== null)));
	setContext('a', 8);
</script>

<i id="m0.1.0.1.0"></i>
