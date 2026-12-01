<script>
	import { writable } from 'svelte/store';
</script>

{const s = writable(1)}
<p>{$s}</p>
