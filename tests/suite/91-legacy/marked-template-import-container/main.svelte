<script>
	import { proxy, inObject, inc } from './data.svelte.js';

	const f = (x) => (x.p ?? x).inner.n;
</script>

<button on:click={inc}>{f(proxy)},{f(inObject)}</button>
