<script>
	import { writable } from 'svelte/store';
	const color = writable('red');
</script>

<div style:$color>x</div>
