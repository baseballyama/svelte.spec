<script module>
	import { state } from './stores.js';

	let count = $state(0);
	console.log(count, () => count);
	export function up() {
		count += 1;
	}
</script>

{count}
