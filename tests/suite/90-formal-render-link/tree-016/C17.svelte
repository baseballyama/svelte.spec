<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('b', 9);
	onDestroy(() => console.log('teardown 0.1.2 1 ' + (document.getElementById('m0.1.2') !== null)));
</script>

<i id="m0.1.2"></i>
