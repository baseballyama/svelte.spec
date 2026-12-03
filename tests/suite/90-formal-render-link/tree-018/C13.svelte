<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 8);
	onDestroy(() => console.log('teardown 1.1.0.1.0.1 1 ' + (document.getElementById('m1.1.0.1.0.1') !== null)));
</script>

<i id="m1.1.0.1.0.1"></i>
