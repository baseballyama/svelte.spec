<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 9);
	onDestroy(() => console.log('teardown 0.0.0.0.2 1 ' + (document.getElementById('m0.0.0.0.2') !== null)));
</script>

<i id="m0.0.0.0.2"></i>
