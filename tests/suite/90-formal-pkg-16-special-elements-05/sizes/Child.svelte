<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:window bind:innerWidth={() => s.v0, (v) => (s.v0 = v)} bind:innerHeight={() => s.v1, (v) => (s.v1 = v)} bind:outerWidth={() => s.v2, (v) => (s.v2 = v)} bind:outerHeight={() => s.v3, (v) => (s.v3 = v)} bind:devicePixelRatio={() => s.v4, (v) => (s.v4 = v)} />

<output>{host.text(s.v0)}</output>
<output>{host.text(s.v1)}</output>
<output>{host.text(s.v2)}</output>
<output>{host.text(s.v3)}</output>
<output>{host.text(s.v4)}</output>
