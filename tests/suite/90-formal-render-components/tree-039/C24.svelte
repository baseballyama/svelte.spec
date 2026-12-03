<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 7);
	onDestroy(() => console.log('teardown 2.0.0.1.0.1 1 ' + (document.getElementById('m2.0.0.1.0.1') !== null)));
</script>

<i id="m2.0.0.1.0.1"></i>
