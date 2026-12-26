<script>
	import Child from './Child.svelte';
	import { subscribed } from './count.js';
	subscribed.length = 0;
	export function names() {
		return subscribed;
	}
</script>

<Child />
