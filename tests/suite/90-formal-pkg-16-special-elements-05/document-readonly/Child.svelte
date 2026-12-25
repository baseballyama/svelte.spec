<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:document bind:activeElement={() => s.v0, (v) => (s.v0 = v)} bind:fullscreenElement={() => s.v1, (v) => (s.v1 = v)} bind:pointerLockElement={() => s.v2, (v) => (s.v2 = v)} bind:visibilityState={() => s.v3, (v) => (s.v3 = v)} />

<output>{host.text(s.v0)}</output>
<output>{host.text(s.v1)}</output>
<output>{host.text(s.v2)}</output>
<output>{host.text(s.v3)}</output>
