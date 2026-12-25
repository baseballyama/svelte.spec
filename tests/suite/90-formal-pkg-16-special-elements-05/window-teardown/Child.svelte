<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:window bind:innerWidth={() => s.v0, (v) => (s.v0 = v)} bind:outerWidth={() => s.v1, (v) => (s.v1 = v)} bind:outerHeight={() => s.v2, (v) => (s.v2 = v)} bind:devicePixelRatio={() => s.v3, (v) => (s.v3 = v)} bind:scrollX={() => s.v4, (v) => (s.v4 = v)} bind:scrollY={() => s.v5, (v) => (s.v5 = v)} />

<output>{host.text(s.v1)}</output>
<output>{host.text(s.v4)}</output>
<output>{host.text(s.v5)}</output>
