<script>
	import { host } from './host.js';
	import Probe from './Probe.svelte';

	let { s } = $props();
</script>

<Probe {s} />
<svelte:window bind:outerWidth={() => s.v0, (v) => (s.v0 = v)} bind:outerHeight={() => s.v1, (v) => (s.v1 = v)} bind:devicePixelRatio={() => s.v2, (v) => (s.v2 = v)} />
<svelte:document bind:activeElement={() => s.v3, (v) => (s.v3 = v)} />

<output>{host.text(s.v4)}</output>
<output>{host.text(s.v5)}</output>
<output>{host.text(s.v6)}</output>
<output>{host.text(s.v7)}</output>
