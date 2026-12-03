<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('b', 1);
	onDestroy(() => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null)));
</script>

<i id="m0.1.0.0"></i>
