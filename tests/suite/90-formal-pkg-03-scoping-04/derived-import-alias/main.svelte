<script module>
	import { readable as derived } from 'svelte/store';
</script>

<script>
	let b = $derived('x');
</script>

<p>{b}</p>
<p>{typeof derived}</p>
