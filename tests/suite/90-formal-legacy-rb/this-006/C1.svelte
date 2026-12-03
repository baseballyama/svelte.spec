<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	const dispatch = createEventDispatcher();
	fires[1] = (t) => dispatch(t);
	export function id() {
		return 1;
	}
</script>

<p>1</p>
