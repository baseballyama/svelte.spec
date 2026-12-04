<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 2);
	onDestroy(() => console.log('teardown 0.2.0.1 1 ' + (document.getElementById('m0.2.0.1') !== null)));
</script>

<i id="m0.2.0.1"></i>
