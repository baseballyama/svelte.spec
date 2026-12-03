<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	const dispatch = createEventDispatcher();
	fires[3] = (t) => dispatch(t);
	export function id() {
		return 3;
	}
</script>

<p>3</p>
