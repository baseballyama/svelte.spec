<script>
	import { logged } from './store.js';
	const shared = logged('hello', 's');
	async function get_store() {
		return shared;
	}
	const s = await get_store();
</script>

<p>{$s}</p>
