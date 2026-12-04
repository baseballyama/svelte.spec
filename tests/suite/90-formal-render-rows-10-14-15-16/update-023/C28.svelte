<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('c', 8);
	onDestroy(() => console.log('teardown 2.1.1.0.0 1 ' + (document.getElementById('m2.1.1.0.0') !== null)));
</script>

<i id="m2.1.1.0.0"></i>
