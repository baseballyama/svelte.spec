<script>
	import { logged } from './store.js';
	const s = logged({ a: 'x' }, 's');
</script>

<input bind:value={$s.a} />
<p>{$s.a}</p>
