<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 7);
	onDestroy(() => console.log('teardown 0.0.2.1 1 ' + (document.getElementById('m0.0.2.1') !== null)));
	setContext('a', 5);
</script>

<i id="m0.0.2.1"></i>
