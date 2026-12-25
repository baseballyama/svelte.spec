<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:window bind:scrollX={() => s.v0, (v) => (s.v0 = v)} bind:outerWidth={() => s.v1, (v) => (s.v1 = v)} />

<output>{host.text(s.v0)}</output>
