<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 4);
	onDestroy(() => console.log('teardown 2.0.0.2 1 ' + (document.getElementById('m2.0.0.2') !== null)));
</script>

<i id="m2.0.0.2"></i>
