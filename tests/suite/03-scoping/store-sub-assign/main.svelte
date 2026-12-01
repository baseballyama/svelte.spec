<script>
	import { logged } from './store.js';
	const s = logged(1, 's');
</script>

<button onclick={() => console.log('result', ($s = 5))}>set</button>
<p>{$s}</p>
