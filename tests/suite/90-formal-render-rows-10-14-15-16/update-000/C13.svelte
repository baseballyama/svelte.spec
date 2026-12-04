<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 3);
	setContext('b', 4);
	onDestroy(() => console.log('teardown 0.1.0.0.0 2 ' + (document.getElementById('m0.1.0.0.0') !== null)));
</script>

<i id="m0.1.0.0.0"></i>
