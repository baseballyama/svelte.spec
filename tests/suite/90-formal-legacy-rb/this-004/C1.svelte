<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	import C2 from './C2.svelte';
	const dispatch = createEventDispatcher();
	fires[1] = (t) => dispatch(t);
	export function id() {
		return 1;
	}
</script>

<C2 on:b={function () { console.log('10:' + show(this)); }} on:a={function () { console.log('11:' + show(this)); }} on:a />
