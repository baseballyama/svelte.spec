<script>
	import { createEventDispatcher } from 'svelte';
	import { fires, show } from './reg.js';
	import C1 from './C1.svelte';
	const dispatch = createEventDispatcher();
	fires[0] = (t) => dispatch(t);
	export function id() {
		return 0;
	}
</script>

<C1 on:b={function () { console.log('10:' + show(this)); }} on:b on:a={function () { console.log('11:' + show(this)); }} />
