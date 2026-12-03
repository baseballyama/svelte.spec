<script>
	import { onDestroy } from 'svelte';
	console.log('init 2.1.1.0.1.1 0');
	console.log('init 2.1.1.0.1.1 1');
	onDestroy(() => console.log('teardown 2.1.1.0.1.1 2 ' + (document.getElementById('m2.1.1.0.1.1') !== null)));
</script>

<i id="m2.1.1.0.1.1"></i>
