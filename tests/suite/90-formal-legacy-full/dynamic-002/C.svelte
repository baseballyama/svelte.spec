<script>
	import { onDestroy } from 'svelte';
	export let tag;
	console.log('create C', tag);
	onDestroy(() => console.log('destroy C', tag));
</script>

<p>C {tag}</p>
