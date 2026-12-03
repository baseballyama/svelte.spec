<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	import C3 from './C3.svelte';
	const dispatch = createEventDispatcher();
	fires[2] = (t) => dispatch(t);
	export function id() {
		return 2;
	}
</script>

<C3 on:b={function () { console.log('12:' + show(this)); }} />
