<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	const dispatch = createEventDispatcher();
	fires[2] = (t) => dispatch(t);
	export function id() {
		return 2;
	}
</script>

<p>2</p>
