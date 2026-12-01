<script>
	import { logged } from './store.js';
	const s = logged(1, 's');
</script>

<button onclick={() => console.log($s++, ++$s, $s--, --$s)}>go</button>
<p>{$s}</p>
